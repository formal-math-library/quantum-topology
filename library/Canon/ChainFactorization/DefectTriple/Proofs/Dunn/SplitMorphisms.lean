import Canon.Bridge.Proofs.FactorizationHomology.CubeCollage.Active
import Canon.Bridge.Proofs.FactorizationHomology.Properties.Parts
import Canon.Bridge.Proofs.FactorizationHomology.Properties.Split

/-!
# Morphisms between the splittings of families of unions of cubes

A morphism out of a family of single cubes that forgets no member is determined by its composite
with any morphism after which it still forgets none, and it lifts along exact morphisms.  So the
morphism between the splittings of two families over a morphism to unions of cubes is, up to an
isomorphism, a projection to some members.

## Main definitions and results

* `FactorizationHomology.FrFam.eq_of_comp_eq`, `FrFam.exists_comp_eq_of_singles`.
* `FactorizationHomology.RectFam.isRectilinear_of_comp_unionHom`.
* `FactorizationHomology.RectFam.selectProj`, `RectFam.exists_selectProj_comp_iso_of_split`.
-/

universe w

open CategoryTheory Simplicial Opposite

noncomputable section

namespace FactorizationHomology

variable {n : ℕ}

namespace FrFam

variable {A X Y : FrFam.{w} n}

/-- Morphisms out of a family of single cubes with one composite that forgets no member are
equal. -/
theorem eq_of_comp_eq (hA : ∀ a, A.piece a = Sum.inl 1) {f : X ⟶ Y} {v v' : A ⟶ X}
    (hne : ∀ a, Hom.index (v ≫ f) a ≠ none) (h : v ≫ f = v' ≫ f) : v = v' := by
  refine Subtype.ext (funext fun a => ?_)
  have := nonempty_pts_of_eq_cube (hA a)
  obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.1 (hne a)
  have hsplit : ∀ {x : A ⟶ X}, Hom.index (x ≫ f) a = some j →
      ∃ i, Hom.index x a = some i ∧ Hom.index f i = some j := fun {x} hx =>
    Option.bind_eq_some_iff.1 ((Slot.index_comp f.1 (x.1 a)).symm.trans hx)
  obtain ⟨i, hi, hij⟩ := hsplit hj
  obtain ⟨i', hi', hij'⟩ := hsplit (x := v') (by rw [← h]; exact hj)
  have e := congrArg (fun F : A ⟶ Y => F.1 a) h
  simp only [comp_val] at e
  rw [Hom.emb_spec v hi, Hom.emb_spec v' hi', Slot.comp_inr_inr f.1 i _ (Hom.emb_spec f hij),
    Slot.comp_inr_inr f.1 i' _ (Hom.emb_spec f hij')] at e
  have he := eq_of_heq (Sigma.mk.inj (Sum.inr.inj e)).2
  obtain rfl : i = i' := by
    by_contra hii
    obtain ⟨p⟩ := this
    exact Set.disjoint_left.1 (Hom.disjoint_emb f (j := j) ⟨i, hij⟩ ⟨i', hij'⟩
      fun h => hii (congrArg Subtype.val h)) ⟨_, rfl⟩
        ⟨_, (DFunLike.congr_fun (congrArg Emb1.map he) p).symm⟩
  rw [Hom.emb_spec v hi, Hom.emb_spec v' hi', Emb1.comp_left_injective _ he]

/-- A morphism out of a family of single cubes that forgets no member lifts along every exact
morphism to its target. -/
theorem exists_comp_eq_of_singles (hA : ∀ a, A.piece a = Sum.inl 1) {f : X ⟶ Y}
    (hf : Hom.IsExact f) (z : A ⟶ Y) : ∃ v : A ⟶ X, v ≫ f = z := by
  obtain ⟨m, e, he, g, rfl, hg, hgne⟩ := hf.exists_eq_partProj_comp
  obtain ⟨x, hx⟩ := (hg.bijective_comp hgne hA (T := PUnit.{1})).2
    ⟨fun _ => z, continuous_const⟩
  refine ⟨x PUnit.unit ≫ partIncl X he, ?_⟩
  rw [Category.assoc, ← Category.assoc (partIncl X he), partIncl_comp_partProj, Category.id_comp]
  exact DFunLike.congr_fun hx PUnit.unit

end FrFam

namespace RectFam

variable {m l : ℕ} {k : Fin m → ℕ} {α : Fin m → Option (Fin l)} {N : Fin l → ℕ}
  (e : ∀ j, (Σ i : {i // α i = some j}, Fin (k i)) ≃ Fin (N j))

/-- The family of some members of a family of unions of cubes. -/
def select (a : RectFam.{w} n) {r : ℕ} (ι : Fin r → Fin a.1.card) : RectFam.{w} n :=
  ⟨FrFam.of (a.1.piece ∘ ι),
    (isRectilinear_id_iff _).2 fun p => (isRectilinear_id_iff a.1).1 a.2 (ι p)⟩

/-- The projection of a family of unions of cubes to some of its members. -/
def selectProj (a : RectFam.{w} n) {r : ℕ} {ι : Fin r → Fin a.1.card} (hι : Function.Injective ι) :
    a ⟶ select a ι :=
  ⟨FrFam.partProj a.1 hι, FrFam.isRectilinear_partProj a.1 hι a.2⟩

/-- Rectilinearity is reflected along the morphism to unions of cubes, on morphisms that forget
no member after it. -/
theorem isRectilinear_of_comp_unionHom {c : RectFam.{w} n}
    {x : c.1 ⟶ (cubes.{w} (n := n) k).1}
    (hx : FrFam.Hom.IsRectilinear (x ≫ (unionHom.{w} (n := n) e).1))
    (hne : ∀ i, FrFam.Hom.index (x ≫ (unionHom.{w} (n := n) e).1) i ≠ none) :
    FrFam.Hom.IsRectilinear x := by
  obtain ⟨m', k', rfl⟩ := exists_eq_cubes c
  intro i
  rcases hs : x.1 i with v | ⟨p, ε⟩
  · exact trivial
  have hi := hx i
  have hn : ((x ≫ (unionHom.{w} (n := n) e).1).1 i).index ≠ none := hne i
  rw [FrFam.comp_val, hs] at hi hn
  obtain ⟨j, hp⟩ : ∃ j, α p = some j := by
    refine Option.ne_none_iff_exists'.1 fun h => hn ?_
    rw [FrFam.Slot.index_comp]
    exact (index_unionSlot.{w} (n := n) e p).trans h
  have hcomp := FrFam.Slot.comp_inr_inr (Y := cubesFam.{w} (n := n) k)
    (Z := cubesFam.{w} (n := n) N) (unionHom.{w} (n := n) e).1.1 p ε
    (unionSlot_of_some.{w} (n := n) e hp)
  replace hi := hcomp ▸ hi
  obtain ⟨-, hc⟩ := isRectPair_iff.1 hi
  refine isRectPair_iff.2 ⟨ε.injective_map, fun q => ?_⟩
  obtain ⟨j', ρ, hρ⟩ := hc q
  let y₀ : Cube n := ⟨0, fun _ => by simp⟩
  refine ⟨(ε.map (q, y₀)).1, ρ, fun y => ⟨?_, fun t => (one_mul _).symm.trans ((hρ y).2 t)⟩⟩
  refine Prod.ext ?_ (congrArg Prod.snd (hρ y).1 :)
  have h₁ := (congrArg Prod.fst (hρ y).1).trans (congrArg Prod.fst (hρ y₀).1).symm
  exact eq_of_heq (Sigma.mk.inj ((e j).injective h₁)).2

/-- The morphism between the splittings of two families over a morphism to unions of cubes is a
projection to some members followed by an isomorphism. -/
theorem exists_selectProj_comp_iso_of_split {A B : RectFam.{w} n}
    (hA : ∀ p, A.1.piece p = Sum.inl 1) (hB : ∀ p, B.1.piece p = Sum.inl 1)
    {uA : A ⟶ cubes k} (huA : FrFam.Hom.IsExact uA.1)
    (hrA : ∀ x : B.1 ⟶ A.1, FrFam.Hom.IsRectilinear (x ≫ uA.1) → FrFam.Hom.IsRectilinear x)
    {uB : B ⟶ cubes N} (hneB : ∀ p, FrFam.Hom.index uB.1 p ≠ none)
    {y : A ⟶ B} (hy : y ≫ uB = uA ≫ unionHom e) :
    ∃ (r : ℕ) (ι : Fin r → Fin A.1.card) (hι : Function.Injective ι)
      (t : select A ι ≅ B), y = selectProj A hι ≫ t.hom := by
  classical
  -- the section of the morphism
  obtain ⟨v, hv⟩ := FrFam.exists_comp_eq_of_singles hB (isExact_unionHom.{w} (n := n) e) uB.1
  have hvr : FrFam.Hom.IsRectilinear v :=
    isRectilinear_of_comp_unionHom e (hv.symm ▸ uB.2) (hv.symm ▸ hneB)
  obtain ⟨x, hx⟩ := FrFam.exists_comp_eq_of_singles hB huA v
  let s : B ⟶ A := ⟨x, hrA x (hx.symm ▸ hvr)⟩
  have hs : s ≫ uA ≫ unionHom e = uB := Subtype.ext (by
    change x ≫ uA.1 ≫ _ = _
    rw [← Category.assoc, hx]
    exact hv)
  have hsy : s.1 ≫ y.1 = 𝟙 B.1 := by
    refine FrFam.eq_of_comp_eq hB (f := uB.1) ?_ ?_
    · intro p
      rw [show (s.1 ≫ y.1) ≫ uB.1 = uB.1 from
        (congrArg Subtype.val ((Category.assoc s y uB).trans ((congrArg (s ≫ ·) hy).trans hs)))]
      exact hneB p
    · rw [Category.id_comp]
      exact congrArg Subtype.val ((Category.assoc s y uB).trans ((congrArg (s ≫ ·) hy).trans hs))
  -- the members that are not forgotten
  let σ := Fintype.equivFin {p : Fin A.1.card // FrFam.Hom.index y.1 p ≠ none}
  have hι : Function.Injective fun q => (σ.symm q).1 :=
    Subtype.val_injective.comp σ.symm.injective
  let M := select A fun q => (σ.symm q).1
  let π : A ⟶ M := selectProj A hι
  let i : M ⟶ A := ⟨FrFam.partIncl A.1 hι, FrFam.isRectilinear_partIncl A.1 hι A.2⟩
  have hout : ∀ p, (∀ q, (σ.symm q).1 ≠ p) → FrFam.Hom.index y.1 p = none := fun p hp =>
    by_contra fun h => hp (σ ⟨p, h⟩) (congrArg Subtype.val (σ.symm_apply_apply _))
  have hπi : π ≫ i ≫ y = y := Subtype.ext
    ((Category.assoc _ _ _).symm.trans (FrFam.partProj_comp_partIncl_comp A.1 hι y.1 hout))
  have hiy : ∀ q, FrFam.Hom.index ((i ≫ y).1 ≫ uB.1) q ≠ none := fun q => by
    obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.1 (σ.symm q).2
    have h : ((i ≫ y).1.1 q).index = some p :=
      ((congrArg FrFam.Slot.index (FrFam.comp_val i.1 y.1 q)).trans
        (FrFam.Slot.index_comp y.1.1 (i.1.1 q))).trans hp
    exact fun hq => hneB p (((congrArg (Option.bind · fun j => (uB.1.1 j).index) h).symm.trans
      ((congrArg FrFam.Slot.index (FrFam.comp_val (i ≫ y).1 uB.1 q)).trans
        (FrFam.Slot.index_comp uB.1.1 _)).symm).trans hq)
  have hinv : (i ≫ y) ≫ (s ≫ π) = 𝟙 M := by
    have h : ((i ≫ y) ≫ s).1 = i.1 := by
      refine FrFam.eq_of_comp_eq (A := M.1) (fun q => hA _) (f := (uA ≫ unionHom e).1) ?_ ?_
      · intro q
        rw [show ((i ≫ y) ≫ s).1 ≫ (uA ≫ unionHom e).1 = (i ≫ y).1 ≫ uB.1 from
          congrArg Subtype.val ((Category.assoc (i ≫ y) s _).trans (congrArg ((i ≫ y) ≫ ·) hs))]
        exact hiy q
      · exact congrArg Subtype.val ((Category.assoc (i ≫ y) s _).trans
          ((congrArg ((i ≫ y) ≫ ·) hs).trans ((Category.assoc i y uB).trans
            (congrArg (i ≫ ·) hy))))
    rw [← Category.assoc, show (i ≫ y) ≫ s = i from Subtype.ext h]
    exact Subtype.ext (FrFam.partIncl_comp_partProj A.1 hι)
  refine ⟨_, _, hι, ⟨i ≫ y, s ≫ π, hinv, ?_⟩, hπi.symm⟩
  rw [Category.assoc, hπi]
  exact Subtype.ext hsy

end RectFam

end FactorizationHomology
