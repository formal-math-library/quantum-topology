/-
The object under a centre is the endomorphism object of the algebra as a module over itself.
-/
import Canon.ChainFactorization.DefectTriple.Proofs.Centre.CentreOnSlices
import Canon.Lemmas.ChainFactorization.EnvelopeHochschild
import Canon.Lemmas.FurtherTheory.DefectTriples.IntervalValues

/-!
# Centres and endomorphism objects

In a tensor-presentable category the centre of an algebra over cubes has as underlying object the
endomorphism object of the algebra as a module over itself (Lurie, *Higher algebra*, 5.3.1.30).  In
particular so has its higher Hochschild cohomology.

## Main results

* `FieldTheoryResults.DefectTriple.isEndomorphismObject_of_isCentre`
* `FieldTheoryResults.DefectTriple.isEndomorphismObject_of_isHigherHochschildCohomology`
-/

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite InfinityCat ChainFactorization FactorizationHomology

noncomputable section

namespace FieldTheoryResults.DefectTriple

open Squares

variable {d : ℕ}

/-- The identity of an object as an arrow out of it and among all arrows. -/
theorem cellArrows_id {D : SSet.{1}} (s : D _⦋0⦌) :
    (cellArrows (𝟙 D) (SSet.const s)).app _ (altSliceUnder.id s) =
      (arrowsFrom.idArrow (𝟙 D)).app _ s := by
  have h : (arrowsFrom.idArrow (𝟙 D)).app _ s =
      SSet.yonedaEquiv ((SSet.const s : (Δ[0] : SSet.{1}) ⟶ D) ≫ arrowsFrom.idArrow (𝟙 D)) := by
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
  have h' : (altSliceUnder.id s).1 = (SSet.const s, SSet.const s) := rfl
  rw [h]
  refine congrArg SSet.yonedaEquiv (arrowsFrom.hom_ext ?_ ?_)
  · refine (arrowsFrom.mk_base _ _ _).trans ?_
    rw [Category.assoc, arrowsFrom.idArrow_base, Category.comp_id]
    rfl
  · refine (arrowsFrom.homotopy_mk _ _ _).trans ?_
    rw [arrowsFrom.homotopy_comp, arrowsFrom.homotopy_idArrow]
    rfl

/-- The algebra colour as a small family. -/
def algebraLetter : SmallFamily.{1} :=
  ⟨⟨ModuleFamily.algebra, show Function.Bijective ModuleFamily.algebra.index from
    ⟨fun _ _ _ => Subsingleton.elim (α := Fin 1) _ _,
      fun _ => ⟨(0 : Fin 1), Subsingleton.elim (α := Fin 1) _ _⟩⟩⟩,
    by simp [isSmall, ModuleFamily.algebra]⟩

/-- The algebra colour among the pointed modules. -/
def pointedAlgebra : (pointedModules : SSet.{1}) _⦋0⦌ :=
  Subtype.mk (Subtype.mk (nerveEquiv.symm ModuleFamily.algebra)
      (by intro _; exact algebraLetter.1.2))
    (by intro _ i j _; exact Subsingleton.elim (α := Fin 1) i j)

/-- The algebra colour as a word. -/
theorem letter_empty :
    (smallInclusion ≫ nerveMap splitInclusion).app (op ⦋0⦌)
        (nerveEquiv.symm algebraLetter : (nerve SmallFamily.{1}) _⦋0⦌) =
      nerveEquiv.symm ModuleFamily.algebra :=
  rfl

/-- A small family is an object of the left module operad. -/
theorem small_mem_moduleOperad (x : SmallFamily.{1}) :
    (nerveEquiv.symm (splitInclusion.obj x.obj) : (nerve ModuleFamily.{1}) _⦋0⦌) ∈
      moduleOperad.obj (op ⦋0⦌) := by
  obtain ⟨⟨x, hx⟩, hx'⟩ := x
  intro _
  exact hx

/-- The object `M` is the endomorphism object of the algebra `B` as a module over itself: it is
the object under a final action on `B` by maps of modules. -/
def IsEndomorphismObject {D X : SSet.{1}} (p : D ⟶ NFin.{1}) (q : X ⟶ NFin.{1}) (B : D ⟶ X)
    (s : D _⦋0⦌) (M : X _⦋0⦌) : Prop :=
  ∃ w : (selfActions p q B s : SSet.{1}) _⦋0⦌, IsHomTerminal _ w ∧
    ∃ e : Edge (((homVertexEquiv _ _).symm w.1).app (op ⦋0⦌)
      (pointedAlgebra, altSliceUnder.id s)) M, IsInvertibleEdge e

/-- A final object of a simplicial subset is one of an equal subset. -/
theorem exists_isHomTerminal_of_eq {X : SSet.{1}} {A A' : X.Subcomplex} (h : A = A')
    {z : (A : SSet.{1}) _⦋0⦌} (hz : IsHomTerminal (A : SSet.{1}) z) :
    ∃ w : (A' : SSet.{1}) _⦋0⦌, w.1 = z.1 ∧ IsHomTerminal (A' : SSet.{1}) w := by
  subst h
  exact ⟨z, rfl, hz⟩

/-- The value of a map of two variables at a pair of vertices. -/
theorem uncurry_app_vertices {A T Y : SSet.{1}} (g : T ⟶ (ihom A).obj Y) (a : A _⦋0⦌)
    (t : T _⦋0⦌) :
    (uncurry g).app (op ⦋0⦌) (a, t) = ((homVertexEquiv _ _).symm (g.app _ t)).app (op ⦋0⦌) a := by
  rw [homVertexEquiv_symm_app_eq_lift_comp_uncurry]
  exact (congrArg (fun t => (uncurry g).app (op ⦋0⦌) (a, t)) (SSet.const_app_vertex t a)).symm

/-- The value of a restricted map at a vertex. -/
theorem pre_app_vertices {A A' Y : SSet.{1}} (g : A' ⟶ A) (v : ((ihom A).obj Y) _⦋0⦌)
    (a : A' _⦋0⦌) :
    ((homVertexEquiv _ _).symm (((MonoidalClosed.pre g).app Y).app _ v)).app (op ⦋0⦌) a =
      ((homVertexEquiv _ _).symm v).app (op ⦋0⦌) (g.app _ a) := by
  refine (uncurry_app_vertices ((MonoidalClosed.pre g).app Y) a v).symm.trans ?_
  rw [MonoidalClosed.uncurry_pre]
  refine Eq.trans ?_ (uncurry_app_vertices (𝟙 ((ihom A).obj Y)) (g.app _ a) v)
  rw [MonoidalClosed.uncurry_id_eq_ev]
  rfl

/-- Restriction along an isomorphism is an isomorphism. -/
theorem isIso_pre_app {A A' : SSet.{1}} (g : A' ⟶ A) [IsIso g] (Y : SSet.{1}) :
    IsIso ((MonoidalClosed.pre g).app Y) := by
  refine ⟨(MonoidalClosed.pre (inv g)).app Y, ?_, ?_⟩ <;>
    rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map] <;> simp

/-- An isomorphism restricts to one from the preimage of a simplicial subset. -/
theorem isIso_fromPreimage {X Y : SSet.{1}} (A : Y.Subcomplex) (f : X ⟶ Y) [IsIso f] :
    IsIso (A.fromPreimage f) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro n
  have hf := (isIso_iff_bijective (f.app n)).1 inferInstance
  rw [isIso_iff_bijective]
  refine ⟨fun x y h => Subtype.ext (hf.1 (congrArg Subtype.val h)), ?_⟩
  rintro ⟨y, hy⟩
  obtain ⟨x, rfl⟩ := hf.2 y
  exact ⟨⟨x, hy⟩, rfl⟩

/-- A fibre is the preimage of a fibre of an isomorphic map. -/
theorem fibre_eq_preimage {X Y X' Y' : SSet.{1}} (p : X ⟶ Y) (p' : X' ⟶ Y') (r : X ⟶ X')
    (s : Y ⟶ Y') [IsIso s] (h : p ≫ s = r ≫ p') (y : Y _⦋0⦌) :
    fibre p y = (fibre p' (s.app _ y)).preimage r := by
  ext n x
  have hs : Function.Injective (s.app n) := ((isIso_iff_bijective (s.app n)).1 inferInstance).1
  have hn : s.app n (p.app n x) = p'.app n (r.app n x) :=
    congrArg (fun g : X ⟶ Y' => g.app n x) h
  unfold fibre
  first
  | exact ⟨fun hx => hn.symm.trans ((congrArg (s.app n) hx).trans
        (NatTrans.naturality_apply s _ y)),
      fun hx => hs (hn.trans (hx.trans (NatTrans.naturality_apply s _ y).symm))⟩
  | exact ⟨fun ⟨g, hx⟩ => ⟨g, ((NatTrans.naturality_apply s _ y).symm.trans
        (congrArg (s.app n) hx)).trans hn⟩,
      fun ⟨g, hx⟩ => ⟨g, hs ((NatTrans.naturality_apply s _ y).trans (hx.trans hn.symm))⟩⟩
  | simp [← hn, hs.eq_iff]

/-- The map that a restricted vertex stands for. -/
theorem homVertexEquiv_symm_pre {A A' Y : SSet.{1}} (g : A' ⟶ A) (v : ((ihom A).obj Y) _⦋0⦌) :
    (homVertexEquiv A' Y).symm (((MonoidalClosed.pre g).app Y).app (op ⦋0⦌) v) =
      g ≫ (homVertexEquiv A Y).symm v := by
  change _ = g ≫ (homVertexEquiv A Y).symm ((𝟙 ((ihom A).obj Y) :
    (ihom A).obj Y ⟶ (ihom A).obj Y).app (op ⦋0⦌) v)
  rw [homVertexEquiv_symm_app_eq_lift_comp_uncurry, homVertexEquiv_symm_app_eq_lift_comp_uncurry,
    MonoidalClosed.uncurry_pre, MonoidalClosed.uncurry_id_eq_ev]
  rfl

/-- The map that the image of a vertex stands for. -/
theorem homVertexEquiv_symm_map {A X Y : SSet.{1}} (q : X ⟶ Y) (v : ((ihom A).obj X) _⦋0⦌) :
    (homVertexEquiv A Y).symm (((ihom A).map q).app (op ⦋0⦌) v) =
      (homVertexEquiv A X).symm v ≫ q := by
  change _ = (homVertexEquiv A X).symm ((𝟙 ((ihom A).obj X) :
    (ihom A).obj X ⟶ (ihom A).obj X).app (op ⦋0⦌) v) ≫ q
  rw [homVertexEquiv_symm_app_eq_lift_comp_uncurry, homVertexEquiv_symm_app_eq_lift_comp_uncurry,
    MonoidalClosed.uncurry_id_eq_ev, MonoidalClosed.uncurry_eq, ihom.ev_naturality]
  rfl

/-- The maps over a given one, restricted along an isomorphism. -/
theorem fibre_map_eq_preimage {A A' X Y : SSet.{1}} (g : A' ⟶ A) [IsIso g] (q : X ⟶ Y)
    (P : A ⟶ Y) :
    fibre ((ihom A).map q) (homVertexEquiv A Y P) =
      (fibre ((ihom A').map q) (homVertexEquiv A' Y (g ≫ P))).preimage
        ((MonoidalClosed.pre g).app X) := by
  haveI : IsIso ((MonoidalClosed.pre g).app Y) := isIso_pre_app g Y
  have hv : ((MonoidalClosed.pre g).app Y).app (op ⦋0⦌) (homVertexEquiv A Y P) =
      homVertexEquiv A' Y (g ≫ P) :=
    (Equiv.symm_apply_eq _).1 ((homVertexEquiv_symm_pre g _).trans
      (congrArg (fun u => g ≫ u) (Equiv.symm_apply_apply _ P)))
  have h := fibre_eq_preimage ((ihom A).map q) ((ihom A').map q) ((MonoidalClosed.pre g).app X)
    ((MonoidalClosed.pre g).app Y) ((MonoidalClosed.pre g).naturality q) (homVertexEquiv A Y P)
  rw [hv] at h
  exact h

/-- The vertices of a simplex of maps over a given one are maps over it. -/
theorem app_of_mem_fibre_map {A X Y : SSet.{1}} (q : X ⟶ Y) (P : A ⟶ Y)
    {n : SimplexCategoryᵒᵖ} {x : ((ihom A).obj X).obj n}
    (hx : x ∈ (fibre ((ihom A).map q) (homVertexEquiv A Y P)).obj n) (v : ⦋0⦌ ⟶ n.unop)
    (z : A _⦋1⦌) :
    q.app (op ⦋1⦌) (((homVertexEquiv A X).symm (((ihom A).obj X).map v.op x)).app (op ⦋1⦌) z) =
      P.app (op ⦋1⦌) z := by
  have hy : ∀ g : (op ⦋0⦌ : SimplexCategoryᵒᵖ) ⟶ op ⦋0⦌,
      ((ihom A).obj Y).map g (homVertexEquiv A Y P) = homVertexEquiv A Y P := fun g => by
    rw [show g = 𝟙 _ from Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _),
      ((ihom A).obj Y).map_id]
    rfl
  have h : ((ihom A).obj X).map v.op x ∈
      (fibre ((ihom A).map q) (homVertexEquiv A Y P)).obj (op ⦋0⦌) :=
    (fibre ((ihom A).map q) (homVertexEquiv A Y P)).map v.op hx
  have h' : ((ihom A).map q).app (op ⦋0⦌) (((ihom A).obj X).map v.op x) =
      homVertexEquiv A Y P := by
    unfold fibre at h
    first
    | exact Eq.trans h (hy _)
    | exact Eq.trans h (SSet.const_app_vertex _ _)
    | (obtain ⟨g, hg⟩ := h
       exact hg.symm.trans (hy _))
    | (obtain ⟨g, hg⟩ := h
       exact hg.symm.trans (SSet.const_app_vertex _ _))
    | (obtain ⟨g, hg⟩ := h
       exact hg.symm.trans (hy (SSet.stdSimplex.objEquiv g).op))
    | simpa [hy] using h
  have h'' := (homVertexEquiv_symm_map q _).symm.trans ((Equiv.symm_apply_eq _).2 h')
  exact congrArg (fun u : A ⟶ Y => u.app (op ⦋1⦌) z) h''

/-- The value of a vertex of a restricted simplex of maps. -/
theorem pre_app_map {A A' X : SSet.{1}} (g : A' ⟶ A) {n : SimplexCategoryᵒᵖ}
    (x : ((ihom A).obj X).obj n) (v : ⦋0⦌ ⟶ n.unop) (z : A' _⦋1⦌) :
    ((homVertexEquiv A' X).symm (((ihom A').obj X).map v.op
      (((MonoidalClosed.pre g).app X).app n x))).app (op ⦋1⦌) z =
    ((homVertexEquiv A X).symm (((ihom A).obj X).map v.op x)).app (op ⦋1⦌)
      (g.app (op ⦋1⦌) z) := by
  have hcomp : ∀ u : A ⟶ X, (g ≫ u).app (op ⦋1⦌) z = u.app (op ⦋1⦌) (g.app (op ⦋1⦌) z) :=
    fun _ => rfl
  have h₁ := (congrArg (homVertexEquiv A' X).symm
    (NatTrans.naturality_apply ((MonoidalClosed.pre g).app X) v.op x).symm).trans
      (homVertexEquiv_symm_pre g _)
  have h₂ := congrArg (fun u : A' ⟶ X => u.app (op ⦋1⦌) z) h₁
  exact h₂.trans (hcomp _)

/-- An isomorphism keeps contractible simplicial sets. -/
theorem trivialFibrations_toUnit_of_isIso {X Y : SSet.{1}} (f : X ⟶ Y) [IsIso f]
    (h : trivialFibrations (toUnit X)) : trivialFibrations (toUnit Y) := by
  rw [show toUnit Y = inv f ≫ toUnit X from toUnit_unique _ _]
  unfold trivialFibrations at h ⊢
  exact (MorphismProperty.cancel_left_of_respectsIso _ (inv f) _).2 h

/-- An isomorphism keeps final objects. -/
theorem isHomTerminal_of_isIso {X Y : SSet.{1}} (f : X ⟶ Y) [IsIso f] {z : X _⦋0⦌}
    (hz : IsHomTerminal X z) : IsHomTerminal Y (f.app _ z) := by
  intro y
  obtain ⟨x, rfl⟩ : ∃ x, f.app _ x = y :=
    ⟨(inv f).app _ y, congrArg (fun g : Y ⟶ Y => g.app (op ⦋0⦌) y) (IsIso.inv_hom_id f)⟩
  have h := hz x
  have hev (c : (Δ[1] : SSet.{1}) _⦋0⦌) :
      (lift (SSet.const c) (𝟙 _) ≫ (ihom.ev (Δ[1] : SSet.{1})).app X) ≫ f =
        (ihom (Δ[1] : SSet.{1})).map f ≫
          lift (SSet.const c) (𝟙 _) ≫ (ihom.ev (Δ[1] : SSet.{1})).app Y := by
    first
    | rfl
    | (rw [Category.assoc, ← ihom.ev_naturality, lift_whiskerLeft_assoc, comp_lift_assoc,
        Category.id_comp, Category.comp_id]
       rfl)
  unfold SSet.homSpace at h ⊢
  exact trivialFibrations_toUnit_of_isIso
    (Limits.pullback.map _ _ _ _ ((ihom (Δ[1] : SSet.{1})).map f) (𝟙 _) (f ⊗ₘ f)
      (by rw [lift_map, comp_lift, hev, hev])
      (by
        rw [lift_map, Category.id_comp]
        congr 1 <;> simp)) h

/-- The pointed modules are the small families. -/
def pointedIso : (pointedModules : SSet.{1}) ≅ nerve SmallFamily.{1} where
  hom :=
    { app n := ↾fun x => ObjectProperty.lift isSmall
        (ObjectProperty.lift isSplit (x.1.1 : ComposableArrows ModuleFamily.{1} _)
          (fun i => x.1.2 (SimplexCategory.const ⦋0⦌ _ i)))
        (fun i => x.2 (SimplexCategory.const ⦋0⦌ _ i))
      naturality _ _ _ := rfl }
  inv :=
    { app n := ↾fun x => ⟨⟨(smallInclusion ≫ nerveMap splitInclusion).app n x,
          fun v => (x.obj (v.toOrderHom 0)).1.2⟩,
        fun v => (x.obj (v.toOrderHom 0)).2⟩
      naturality _ _ _ := rfl }
  hom_inv_id := rfl
  inv_hom_id := rfl

/-- A coCartesian edge between objects of a full simplicial subset is coCartesian in it. -/
theorem isCoCartesianEdge_fullSubcomplex {X Y : SSet.{1}} (p : X ⟶ Y) (S : Set (X _⦋0⦌))
    (e : (InfinityCat.fullSubcomplex X S : SSet.{1}) _⦋1⦌) (h : IsCoCartesianEdge p e.1) :
    IsCoCartesianEdge ((InfinityCat.fullSubcomplex X S).ι ≫ p) e := by
  unfold IsCoCartesianEdge at h ⊢
  intro n σ₀ τ h₀ h₁
  have h₂ := congrArg
    (fun z : (InfinityCat.fullSubcomplex X S : SSet.{1}) _⦋1⦌ => z.1) h₁
  obtain ⟨σ, hσ, hτ⟩ := h n (σ₀ ≫ (InfinityCat.fullSubcomplex X S).ι) τ
    ((Category.assoc _ _ _).trans h₀) h₂
  have hx : SSet.yonedaEquiv σ ∈ (InfinityCat.fullSubcomplex X S).obj (op ⦋n + 2⦌) := by
    intro v
    let w : (Δ[n + 2] : SSet.{1}) _⦋0⦌ :=
      (Δ[n + 2] : SSet.{1}).map v.op (SSet.yonedaEquiv (𝟙 (Δ[n + 2] : SSet.{1})))
    have hw : w ∈ (SSet.horn.{1} (n + 2) 0).obj (op ⦋0⦌) := by
      rw [SSet.horn_obj_zero]
      trivial
    let y := σ₀.app (op ⦋0⦌) ⟨w, hw⟩
    have h₃ : SSet.yonedaEquiv σ =
        σ.app _ (SSet.yonedaEquiv (𝟙 (Δ[n + 2] : SSet.{1}))) := by
      rw [← SSet.yonedaEquiv_comp, Category.id_comp]
    have h₄ : X.map v.op (SSet.yonedaEquiv σ) = y.1 := by
      rw [h₃]
      exact (NatTrans.naturality_apply σ v.op _).symm.trans
        (congrArg (fun g : (Λ[n + 2, 0] : SSet.{1}) ⟶ X => g.app (op ⦋0⦌) ⟨w, hw⟩) hσ)
    have h₅ : X.map (𝟙 ⦋0⦌).op y.1 ∈ S := y.2 (𝟙 _)
    rw [op_id, X.map_id] at h₅
    change X.map v.op (SSet.yonedaEquiv σ) ∈ S
    rw [h₄]
    exact h₅
  obtain ⟨σ', hσ'⟩ : ∃ σ' : (Δ[n + 2] : SSet.{1}) ⟶ (InfinityCat.fullSubcomplex X S : SSet.{1}),
      σ' ≫ (InfinityCat.fullSubcomplex X S).ι = σ := by
    let z : (InfinityCat.fullSubcomplex X S : SSet.{1}) _⦋n + 2⦌ := ⟨SSet.yonedaEquiv σ, hx⟩
    have hz := congrArg (fun y : (InfinityCat.fullSubcomplex X S : SSet.{1}) _⦋n + 2⦌ => y.1)
      (SSet.yonedaEquiv.apply_symm_apply z)
    exact ⟨SSet.yonedaEquiv.symm z,
      SSet.yonedaEquiv.injective ((SSet.yonedaEquiv_comp _ _).trans hz)⟩
  refine ⟨σ', ?_, ?_⟩
  · rw [← cancel_mono (InfinityCat.fullSubcomplex X S).ι, Category.assoc, hσ']
    exact hσ
  · rw [← Category.assoc, hσ']
    exact hτ

/-- The smash product of two inert maps is inert. -/
theorem existsUnique_smash {a b m n : ℕ} (f : Fin a → Option (Fin b))
    (g : Fin m → Option (Fin n)) (hf : ∀ j, ∃! i, f i = some j) (hg : ∀ j, ∃! i, g i = some j)
    (j : Fin (b * n)) :
    ∃! i : Fin (a * m), ((f i.divNat).bind fun x =>
      Option.map (fun y => finProdFinEquiv (x, y)) (g i.modNat)) = some j := by
  obtain ⟨i₁, h₁, u₁⟩ := hf j.divNat
  obtain ⟨i₂, h₂, u₂⟩ := hg j.modNat
  replace h₁ : f i₁ = some j.divNat := h₁
  replace h₂ : g i₂ = some j.modNat := h₂
  refine ⟨finProdFinEquiv (i₁, i₂), ?_, fun i hi => ?_⟩
  · have e₁ : (finProdFinEquiv (i₁, i₂)).divNat = i₁ :=
      congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (i₁, i₂))
    have e₂ : (finProdFinEquiv (i₁, i₂)).modNat = i₂ :=
      congrArg Prod.snd (finProdFinEquiv.symm_apply_apply (i₁, i₂))
    change ((f (finProdFinEquiv (i₁, i₂)).divNat).bind fun x =>
      Option.map (fun y => finProdFinEquiv (x, y)) (g (finProdFinEquiv (i₁, i₂)).modNat)) = some j
    rw [e₁, e₂, h₁, h₂]
    exact congrArg some (finProdFinEquiv.apply_symm_apply j)
  · obtain ⟨x, hx, hi⟩ := Option.bind_eq_some_iff.1 hi
    obtain ⟨y, hy, hi⟩ := Option.map_eq_some_iff.1 hi
    have hj : (x, y) = finProdFinEquiv.symm j := (Equiv.eq_symm_apply _).2 hi
    have hx' : i.divNat = i₁ := u₁ _ (hx.trans (congrArg some (congrArg Prod.fst hj)))
    have hy' : i.modNat = i₂ := u₂ _ (hy.trans (congrArg some (congrArg Prod.snd hj)))
    exact (Equiv.symm_apply_eq _).1 (Prod.ext hx' hy')

/-- The actions of small families are those of the pointed modules. -/
theorem actionsOn_eq_preimage {X : SSet.{1}} (q : X ⟶ NFin.{1})
    (B : (cubeFamilies.{1} d : SSet.{1}) ⟶ X) (s : (singleCubes.{1} d : SSet.{1}) _⦋0⦌) :
    SliceActions.actionsOn q B (altSlice.forget (SSet.const s ≫ 𝟙 (SliceActions.Targets d))) =
      (selfActions (singleCubesProj d) q ((singleCubes.{1} d).ι ≫ B) s).preimage
        ((MonoidalClosed.pre (pointedIso.hom ▷ altSlice (SSet.const s))).app X) := by
  have ha : ∀ e : (nerve SmallFamily.{1}) _⦋1⦌,
      IsCoCartesianEdge moduleEnvelope.{1}
        ((smallInclusion ≫ nerveMap splitInclusion).app (op ⦋1⦌) e) ↔
      IsInertEdgeOver moduleOperad.proj (pointedIso.inv.app (op ⦋1⦌) e).1 := fun e => by
    first
    | exact (moduleOperad.isInertEdgeOver_iff (pointedIso.inv.app (op ⦋1⦌) e).1).symm
    | exact (isInertEdgeOver_moduleOperad_iff (pointedIso.inv.app (op ⦋1⦌) e).1).symm
    | exact isCoCartesianEdge_moduleEnvelope_iff (pointedIso.inv.app (op ⦋1⦌) e).1
    | (unfold IsInertEdgeOver
       refine ⟨fun h => ⟨?_, isCoCartesianEdge_fullSubcomplex moduleEnvelope _
         (pointedIso.inv.app (op ⦋1⦌) e).1 h⟩, fun h => ?_⟩)
  have hb : ∀ l : (altSlice (SSet.const s : (Δ[0] : SSet.{1}) ⟶
        (singleCubes.{1} d : SSet.{1}))) _⦋1⦌,
      l ∈ inertOver (cubeFamilies.proj.{1} d)
        (altSlice.forget (SSet.const s) ≫ (singleCubes.{1} d).ι) ↔
      IsInertEdgeOver (singleCubesProj d)
        ((altSlice.forget (SSet.const s)).app (op ⦋1⦌) l) := fun l => by
    suffices h : ∀ e : (singleCubes.{1} d : SSet.{1}) _⦋1⦌,
        IsCoCartesianEdge (cubeFamilies.proj.{1} d) e.1 ↔
          IsInertEdgeOver (singleCubesProj d) e from
      h ((altSlice.forget (SSet.const s)).app (op ⦋1⦌) l)
    intro e
    open SliceActions in
    first
    | exact (singleCubes.isInertEdgeOver_iff ..).symm
    | exact singleCubes.isInertEdgeOver_iff ..
    | exact (isInertEdgeOver_singleCubesProj_iff ..).symm
    | exact isInertEdgeOver_singleCubesProj_iff ..
    | exact isCoCartesianEdge_singleCubes_iff ..
    | exact (isCoCartesianEdge_singleCubes_iff ..).symm
    | exact (singleCubesProj.isInertEdgeOver_iff ..).symm
    | exact (isInertEdgeOver_singleCubes_iff ..).symm
    | exact isInertEdgeOver_singleCubes_iff ..
    | exact (isInertEdgeOver_singleCubesProj ..).symm
    | exact (isInertEdgeOver_singleCubes ..).symm
    | exact singleCubes.isCoCartesianEdge_iff ..
    | exact (singleCubes.isCoCartesianEdge_iff ..).symm
    | exact isCoCartesianEdge_singleCubesProj_iff ..
    | exact (isCoCartesianEdge_singleCubesProj_iff ..).symm
    | exact isCoCartesianEdge_cubeFamilies_iff ..
    | exact (isCoCartesianEdge_cubeFamilies_iff ..).symm
    | (have h₁ := e.2
       have h₂ := e.1.2
       try unfold singleCubes at h₁
       try unfold cubeFamilies at h₂
       unfold IsInertEdgeOver
       refine ⟨fun h => ⟨?_, isCoCartesianEdge_fullSubcomplex (cubeFamilies.proj.{1} d) _
         e h⟩, fun h => ?_⟩
       all_goals try unfold singleCubesProj
       all_goals try unfold cubeFamilies.proj
       all_goals try unfold NFin.IsInertEdge FinPtd.IsInert)
  have hc : ∀ v : (nerve SmallFamily.{1} ⊗ altSlice (SSet.const s : (Δ[0] : SSet.{1}) ⟶
        (singleCubes.{1} d : SSet.{1})) : SSet.{1}) ⟶ X,
      (∀ z, q.app (op ⦋1⦌) (v.app (op ⦋1⦌) z) =
        (smashProj smallEnvelope (altSlice.forget (SSet.const s) ≫ singleCubesProj d)).app
          (op ⦋1⦌) z) →
      (IsPointedAction q (inertOver (cubeFamilies.proj.{1} d)
          (altSlice.forget (SSet.const s) ≫ (singleCubes.{1} d).ι)) Set.univ v ↔
        (∀ (e : (pointedModules : SSet.{1}) _⦋1⦌) (l : (altSlice (SSet.const s :
            (Δ[0] : SSet.{1}) ⟶ (singleCubes.{1} d : SSet.{1}))) _⦋1⦌),
          IsInertEdgeOver moduleOperad.proj e.1 →
          IsInertEdgeOver (singleCubesProj d)
            ((altSlice.forget (SSet.const s)).app (op ⦋1⦌) l) →
          IsInertEdgeOver q (v.app (op ⦋1⦌) (pointedIso.hom.app (op ⦋1⦌) e, l))) ∧
        ∀ w : (pointedModules : SSet.{1}) _⦋0⦌, (nerveEquiv w.1.1).points.2 = ∅ →
          ∀ l : (altSlice (SSet.const s :
            (Δ[0] : SSet.{1}) ⟶ (singleCubes.{1} d : SSet.{1}))) _⦋1⦌,
          IsCoCartesianEdge q (v.app (op ⦋1⦌) (pointedIso.hom.app (op ⦋1⦌)
            (SimplicialObject.σ (pointedModules : SSet.{1}) 0 w), l))) := by
    intro v hv
    unfold IsPointedAction
    refine and_congr ?_ ?_
    · refine ⟨fun h e l he hl => ⟨?_, h (pointedIso.hom.app _ e) l ((hb l).2 hl)
          ((ha (pointedIso.hom.app _ e)).2 he)⟩,
        fun h e l hl he => (h (pointedIso.inv.app _ e) l ((ha e).1 he) ((hb l).1 hl)).2⟩
      refine (congrArg NFin.IsInertEdge (hv (pointedIso.hom.app _ e, l))).mpr ?_
      have h₁ := he.1
      have h₂ := hl.1
      unfold NFin.IsInertEdge FinPtd.IsInert at h₁ h₂
      have h₃ := existsUnique_smash _ _ h₁ h₂
      exact h₃
    · refine ⟨fun h w hw l => ?_, fun h x hx l _ => ?_⟩
      · have hw' : IsAlgebraFamily (nerveEquiv (pointedIso.hom.app (op ⦋0⦌) w)).obj := by
          first
          | exact hw
          | exact fun i => Set.eq_empty_iff_forall_notMem.1 hw i
        have h' := h (nerveEquiv (pointedIso.hom.app (op ⦋0⦌) w)) hw' l trivial
        exact Eq.subst (motive := fun z : (nerve SmallFamily.{1}) _⦋0⦌ =>
            IsCoCartesianEdge q (v.app (op ⦋1⦌)
              (SimplicialObject.σ (nerve SmallFamily.{1}) 0 z, l)))
          (nerveEquiv.symm_apply_apply (pointedIso.hom.app (op ⦋0⦌) w)) h'
      · have hx' : (nerveEquiv (pointedIso.inv.app (op ⦋0⦌)
            (nerveEquiv.symm x)).1.1).points.2 = ∅ := by
          first
          | exact hx
          | exact Set.eq_empty_iff_forall_notMem.2 fun i => hx i
        exact h (pointedIso.inv.app (op ⦋0⦌) (nerveEquiv.symm x)) hx' l
  let f := pointedIso.hom ▷ altSlice (SSet.const s : (Δ[0] : SSet.{1}) ⟶
    (singleCubes.{1} d : SSet.{1}))
  let P : (nerve SmallFamily.{1} ⊗ altSlice (SSet.const s : (Δ[0] : SSet.{1}) ⟶
      (singleCubes.{1} d : SSet.{1})) : SSet.{1}) ⟶ NFin.{1} :=
    smashProj smallEnvelope (altSlice.forget (SSet.const s) ≫ singleCubesProj d)
  have hP := fibre_map_eq_preimage f q P
  unfold selfActions SliceActions.actionsOn classSections relativeSections
  try unfold fullSections
  ext n x
  have hsec := iff_of_eq (congrArg (fun S => x ∈ S.obj n) hP)
  refine and_congr ⟨?_, ?_⟩ Iff.rfl
  · rintro ⟨h₁, h₂⟩
    refine ⟨hsec.1 h₁, fun v => ?_⟩
    obtain ⟨g₁, g₂⟩ := (hc _ (app_of_mem_fibre_map q P h₁ v)).1 (h₂ v)
    exact ⟨fun e l he hl => (congrArg (IsInertEdgeOver q) (pre_app_map f x v (e, l))).mpr
        (g₁ e l he hl),
      fun w hw l => (congrArg (IsCoCartesianEdge q) (pre_app_map f x v
        (SimplicialObject.σ (pointedModules : SSet.{1}) 0 w, l))).mpr (g₂ w hw l)⟩
  · rintro ⟨h₁, h₂⟩
    refine ⟨hsec.2 h₁, fun v => ?_⟩
    obtain ⟨g₁, g₂⟩ := h₂ v
    exact (hc _ (app_of_mem_fibre_map q P (hsec.2 h₁) v)).2
      ⟨fun e l he hl => (congrArg (IsInertEdgeOver q) (pre_app_map f x v (e, l))).mp
        (g₁ e l he hl),
      fun w hw l => (congrArg (IsCoCartesianEdge q) (pre_app_map f x v
        (SimplicialObject.σ (pointedModules : SSet.{1}) 0 w, l))).mp (g₂ w hw l)⟩

/-- **A centre restricts to a final action by maps of modules**, on the same object. -/
theorem exists_selfActions_of_isCentre {κ : Cardinal.{0}}
    {C : SymmetricMonoidalInfinityCategory.{1}} (hC : C.IsTensorPresentable κ)
    (B : (FunTensor (cubeFamilies.proj.{1} d) C.proj : SSet.{1}) _⦋0⦌)
    {F} (hF : IsCentre (cubeFamilies.proj.{1} d) C.proj B F)
    (s : (singleCubes.{1} d : SSet.{1}) _⦋0⦌) :
    ∃ w : (selfActions (singleCubesProj d) C.proj
        ((singleCubes.{1} d).ι ≫ (homVertexEquiv _ _).symm B.1) s : SSet.{1}) _⦋0⦌,
      IsHomTerminal _ w ∧
      ((homVertexEquiv _ _).symm w.1).app (op ⦋0⦌) (pointedAlgebra, altSliceUnder.id s) =
        ((homVertexEquiv _ _).symm F.1).app (op ⦋0⦌)
          (nerveEquiv.symm ModuleFamily.algebra, s.1) := by
  obtain ⟨y, hyF, hy⟩ := exists_arrowActions_of_isCentre hC B hF
  obtain ⟨z, hzy, hz⟩ := hy (SSet.const s)
  obtain ⟨z', hzz, hz'⟩ := exists_isHomTerminal_of_eq (actionsOn_eq_preimage _ _ s) hz
  let f := (MonoidalClosed.pre (pointedIso.hom ▷ altSlice
    (SSet.const s : (Δ[0] : SSet.{1}) ⟶ (singleCubes.{1} d : SSet.{1})))).app C.total
  haveI : IsIso f := isIso_pre_app _ _
  let P := selfActions (singleCubesProj d) C.proj
    ((singleCubes.{1} d).ι ≫ (homVertexEquiv _ _).symm B.1) s
  haveI : IsIso (P.fromPreimage f) := isIso_fromPreimage P f
  refine ⟨(P.fromPreimage f).app _ z', isHomTerminal_of_isIso (P.fromPreimage f) hz', ?_⟩
  refine (congrArg (fun v => ((homVertexEquiv _ _).symm (f.app _ v)).app (op ⦋0⦌)
    (pointedAlgebra, altSliceUnder.id s)) hzz).trans ?_
  refine (pre_app_vertices _ z.1 _).trans ?_
  refine (congrArg (fun g => g.app (op ⦋0⦌)
    (nerveEquiv.symm algebraLetter, altSliceUnder.id s)) hzy).trans ?_
  refine (congrArg (fun v => ((homVertexEquiv _ _).symm y.1).app (op ⦋0⦌)
    (nerveEquiv.symm algebraLetter, v)) (cellArrows_id s)).trans ?_
  exact congrArg (fun g => g.app (op ⦋0⦌) (nerveEquiv.symm algebraLetter, s)) hyF

/-- **The object under a centre** is the endomorphism object of the algebra as a module over
itself. -/
theorem isEndomorphismObject_of_isCentre {κ : Cardinal.{0}}
    {C : SymmetricMonoidalInfinityCategory.{1}} (hC : C.IsTensorPresentable κ)
    (B : (FunTensor (cubeFamilies.proj.{1} d) C.proj : SSet.{1}) _⦋0⦌)
    {F} (hF : IsCentre (cubeFamilies.proj.{1} d) C.proj B F)
    (s : (singleCubes.{1} d : SSet.{1}) _⦋0⦌) :
    IsEndomorphismObject (singleCubesProj d) C.proj
      ((singleCubes.{1} d).ι ≫ (homVertexEquiv _ _).symm B.1) s
      (((homVertexEquiv _ _).symm F.1).app (op ⦋0⦌)
        (nerveEquiv.symm ModuleFamily.algebra, s.1)) := by
  obtain ⟨w, hw, h⟩ := exists_selfActions_of_isCentre hC B hF s
  exact ⟨w, hw, h ▸ ⟨Edge.id _, isInvertibleEdge_id _⟩⟩

/-- The one interval has the algebra colour. -/
theorem intervalModules_app_oneCube :
    FurtherTheory.intervalModules.{1}.app _ (cubesVertex (d := 1) fun _ : Fin 1 => 1) =
      nerveEquiv.symm ModuleFamily.algebra := by
  have key : ∀ (N : ℕ) (g : Fin N → Fin 1), N = 1 →
      (ComposableArrows.mk₀ (⟨1, leftModuleOperad.Pair.mk N ∅, g⟩ : ModuleFamily.{1}) :
        (nerve ModuleFamily.{1}) _⦋0⦌) = ComposableArrows.mk₀ ModuleFamily.algebra := by
    rintro _ g rfl
    obtain rfl : g = fun _ => 0 := Subsingleton.elim _ _
    rfl
  exact (FurtherTheory.intervalModules_app_cubesVertex _).trans (key _ _ (Fin.sum_univ_one _))

/-- **The object under higher Hochschild cohomology** is the endomorphism object of the algebra as a
module over itself. -/
theorem isEndomorphismObject_of_isHigherHochschildCohomology {κ : Cardinal.{0}}
    {C : SymmetricMonoidalInfinityCategory.{1}} (hC : C.IsTensorPresentable κ)
    {HC : (InfinityCat.core (FunTensor (cubeFamilies.proj.{1} d) C.proj : SSet.{1}) : SSet.{1}) ⟶
      (InfinityCat.core (FunTensor (cubeFamilies.proj.{1} (d + 1)) C.proj : SSet.{1}) : SSet.{1})}
    (h : IsEnvelopeHochschildCohomology C.proj d HC)
    (B : (InfinityCat.core (FunTensor (cubeFamilies.proj.{1} d) C.proj : SSet.{1}) : SSet.{1}) _⦋0⦌)
    (s : (singleCubes.{1} d : SSet.{1}) _⦋0⦌) (hs : s.1 = cubesVertex fun _ : Fin 1 => 1) :
    IsEndomorphismObject (singleCubesProj d) C.proj
      ((singleCubes.{1} d).ι ≫ (homVertexEquiv _ _).symm B.1.1) s
      (((homVertexEquiv _ _).symm (HC.app _ B).1.1).app (op ⦋0⦌)
        (cubesVertex fun _ : Fin 1 => 1)) := by
  obtain ⟨S, -, -, hS, hHC⟩ := h
  obtain ⟨F, hF, hSF⟩ := hS B
  obtain ⟨w, hw, hwF⟩ := exists_selfActions_of_isCentre hC B.1 hF s
  obtain ⟨H, h₀, h₁, -, hH⟩ := hHC.exists_invertibleTransformation
  let a := cubesVertex.{1} (d := 1) fun _ : Fin 1 => 1
  let c := cubesVertex.{1} (d := d) fun _ : Fin 1 => 1
  refine ⟨w, hw, (MapEdge.component H h₀ h₁ ((a, c), B)).ofEq ?_ ?_, isInvertibleEdge_of_edge_eq
    (f := Edge.mk' (SSet.yonedaEquiv (lift (SSet.const _) (𝟙 Δ[1]) ≫ H))) rfl (hH _)⟩
  · rw [uncurry_comp_pre]
    refine (uncurry_app_vertices S (FurtherTheory.intervalModules.app _ a, c) B).trans ?_
    rw [intervalModules_app_oneCube, ← show s.1 = c from hs]
    exact (congrArg (fun v => ((homVertexEquiv _ _).symm v).app (op ⦋0⦌)
      (nerveEquiv.symm ModuleFamily.algebra, s.1)) hSF).trans hwF.symm
  · rw [← Category.assoc, ← Category.assoc, uncurry_comp_pre]
    refine (uncurry_app_vertices _ ((FurtherTheory.cubesProduct (Nat.add_comm 1 d)).app _
      (a, c)) B).trans ?_
    rw [FurtherTheory.cubesProduct_app_cubesVertex]
    rfl

end FieldTheoryResults.DefectTriple

end
