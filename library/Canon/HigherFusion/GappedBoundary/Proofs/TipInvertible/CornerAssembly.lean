/-
Exact factors from a unit corner and a supply of factors of its splittings.
-/
import Canon.HigherFusion.GappedBoundary.Proofs.TipInvertible.CornerFactor
import Canon.HigherFusion.GappedBoundary.Proofs.TipInvertible.EndCorner
import Canon.HigherFusion.GappedBoundary.Proofs.TipInvertible.SameImage
import Canon.HigherFusion.GappedBoundary.Proofs.TipInvertible.UnitCorner
import Canon.HigherFusion.GappedBoundary.Proofs.TipInvertible.WhiskerReading

/-!
# Exact factors through a unit corner

Let `f : u ⟶ x` have a section and `a : x ⟶ s` a unit corner, and let retract classes of arrows
from `u` to `s` split. A splitting `W` of the whiskered corner carries the endomorphisms of `f`,
and these are closed under composition. Any `r` which, followed by some `π`, has the value `W`
and the same endomorphisms there, and for which the unit of `π` is exact, is an exact factor of
`f`.

* `HigherFusion.exists_exactFactor_of_hasUnitCorner`
* `HigherFusion.exists_exactFactor_of_factors`: from factors, sections and exact units.
-/

open CategoryTheory HigherCat HigherCat.Bridge HigherCat.NUpleSimplicialSpace
open BraidedDualizability.Reading
open scoped Bicategory

noncomputable section

namespace HigherFusion

variable {n : ℕ} {X : NUpleSimplicialSpace.{0} (n + 3)} (hX : IsCompleteNFoldSegal X)
  {u x s : X.Obj}

/-- Whiskering by `k` cut to the splitting of a whiskered idempotent is multiplicative. -/
theorem corner_comp {f : (X.homSpace u x).Obj}
    {k : markedObj (n := n + 1) hX x ⟶ markedObj (n := n + 1) hX s} (e : k ⟶ k)
    {w W : (X.homSpace u s).Obj}
    (J : (arrowHom hX u x).obj (hoCat.mk f) ≫ k ≅ (arrowHom hX u s).obj (hoCat.mk w))
    (inc : hoCat.mk W ⟶ hoCat.mk w) (prj : hoCat.mk w ⟶ hoCat.mk W) (hip : inc ≫ prj = 𝟙 _)
    (he : (arrowHom hX u s).map (prj ≫ inc) = J.inv ≫ _ ◁ e ≫ J.hom)
    (t t' : hoCat.mk f ⟶ hoCat.mk f) :
    ((arrowHom hX u s).map inc ≫ (J.inv ≫ (arrowHom hX u x).map t ▷ k ≫ J.hom) ≫
        (arrowHom hX u s).map prj) ≫
      (arrowHom hX u s).map inc ≫ (J.inv ≫ (arrowHom hX u x).map t' ▷ k ≫ J.hom) ≫
        (arrowHom hX u s).map prj =
      (arrowHom hX u s).map inc ≫ (J.inv ≫ (arrowHom hX u x).map (t ≫ t') ▷ k ≫ J.hom) ≫
        (arrowHom hX u s).map prj := by
  have hi : (arrowHom hX u s).map inc ≫ J.inv ≫ _ ◁ e ≫ J.hom = (arrowHom hX u s).map inc := by
    rw [← he, ← Functor.map_comp, ← Category.assoc, hip, Category.id_comp]
  have hi' := (cancel_mono J.inv).2 hi
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id] at hi'
  simp only [Category.assoc]
  rw [← Functor.map_comp_assoc (arrowHom hX u s) prj inc, he]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [← Bicategory.whisker_exchange_assoc, reassoc_of% hi', Functor.map_comp]
  simp

/-- **An exact factor through a unit corner.** -/
theorem exists_exactFactor_of_hasUnitCorner {f : (X.homSpace u x).Obj}
    {g : (X.homSpace x u).Obj}
    (adjf : Bicategory.Adjunction ((arrowHom hX u x).obj (hoCat.mk f))
      ((arrowHom hX x u).obj (hoCat.mk g))) (hf : HasSection hX f g)
    (h₁ : AdmitsAdjointCells (X.cells 1))
    (h₂ : ∀ y z, AdmitsAdjointCells ((X.homSpace y z).cells 1))
    (hic : ∀ {z : X.Obj} (K : (X.homSpace x z).Obj),
      IsIdempotentComplete (hoCat ((X.homSpace x z).homSpace K K)))
    (hfin : ∀ {z : X.Obj} {l l' : (X.homSpace u z).Obj}
      (v : hoCat ((X.homSpace u z).homSpace l l')) (s t : v ⟶ v), s ≫ t = 𝟙 v → t ≫ s = 𝟙 v)
    (hext : ∀ {z : X.Obj} {w : markedObj (n := n + 1) hX u ⟶ markedObj (n := n + 1) hX z}
      {A : markedObj (n := n + 1) hX u ⟶ markedObj (n := n + 1) hX u} {s t : A ≫ w ⟶ w},
      (∀ q : 𝟙 _ ⟶ A, q ▷ w ≫ s = q ▷ w ≫ t) → s = t)
    {a : (X.homSpace x s).Obj} (ha : HasUnitCorner hX a)
    (hsplit : ∀ {w : (X.homSpace u s).Obj} {φ : hoCat.mk w ⟶ hoCat.mk w}, IsIdRetractClass φ →
      ∃ (W : (X.homSpace u s).Obj) (inc : hoCat.mk W ⟶ hoCat.mk w)
        (prj : hoCat.mk w ⟶ hoCat.mk W), inc ≫ prj = 𝟙 _ ∧ prj ≫ inc = φ)
    (P : ∀ p : X.Obj, (X.homSpace u p).Obj → Prop)
    (hfac : ∀ (W : (X.homSpace u s).Obj)
      (G : hoCat ((X.homSpace u x).homSpace f f) ⥤ hoCat ((X.homSpace u s).homSpace W W)),
      G.Full → G.Faithful →
      (∀ t t', hoCat.homMk (G.obj ((compFunctor (isCompleteNFoldSegal_homSpace hX u x) f f f).obj
          (t, t'))).as = hoCat.homMk (G.obj t).as ≫ hoCat.homMk (G.obj t').as) →
      hoCat.homMk (G.obj (hoCat.mk ((X.homSpace u x).idHom f))).as = 𝟙 _ →
      ∃ (p : X.Obj) (r : (X.homSpace u p).Obj) (r' : (X.homSpace p u).Obj)
        (_ : Bicategory.Adjunction ((arrowHom hX u p).obj (hoCat.mk r))
          ((arrowHom hX p u).obj (hoCat.mk r'))) (_ : HasSection hX r r')
        (π : (X.homSpace p s).Obj) (π' : (X.homSpace s p).Obj)
        (adjπ : Bicategory.Adjunction ((arrowHom hX p s).obj (hoCat.mk π))
          ((arrowHom hX s p).obj (hoCat.mk π')))
        (φ : (arrowHom hX u p).obj (hoCat.mk r) ≫ (arrowHom hX p s).obj (hoCat.mk π) ≅
          (arrowHom hX u s).obj (hoCat.mk W))
        (η' : (arrowHom hX p s).obj (hoCat.mk π) ≫ (arrowHom hX s p).obj (hoCat.mk π') ⟶ 𝟙 _)
        (H : hoCat ((X.homSpace u p).homSpace r r) ⥤ hoCat ((X.homSpace u s).homSpace W W)),
        (arrowHom hX u p).obj (hoCat.mk r) ◁ adjπ.unit ≫ _ ◁ η' = 𝟙 _ ∧
        ReadsIdRetract hX
          ((arrowHom hX u p).obj (hoCat.mk r) ◁ η' ≫ _ ◁ adjπ.unit) ∧
        ReadsWhiskering hX φ H ∧
        (∀ t, ∃ y, hoCat.homMk (H.obj y).as = hoCat.homMk (G.obj t).as) ∧
        (∀ y, ∃ t, hoCat.homMk (H.obj y).as = hoCat.homMk (G.obj t).as) ∧ P p r) :
    ∃ (p : X.Obj) (r : (X.homSpace u p).Obj), P p r ∧ IsExactFactor hX f r := by
  obtain ⟨a', adja, -, -, e, he₀, c, j, i, σ, σ', hσ, hσσ, hσr⟩ := ha
  let F := (arrowHom hX u x).obj (hoCat.mk f)
  let σ₀ := j.hom ≫ (arrowHom hX x x).map σ' ≫ i.inv
  have hcut : adja.unit ≫ (arrowHom hX x s).map e ▷ _ =
      i.hom ≫ (arrowHom hX x x).map σ ≫ j.inv := by
    rw [← cancel_mono j.hom]
    simpa using hσ
  have hσ₀ : (adja.unit ≫ (arrowHom hX x s).map e ▷ _) ≫ σ₀ = 𝟙 _ := by
    rw [hcut]
    simp [σ₀, ← Functor.map_comp_assoc, hσσ]
  have hσ₀' : ReadsIdRetract hX (σ₀ ≫ adja.unit ≫ (arrowHom hX x s).map e ▷ _) := by
    convert (readsIdRetract_map (hX := hX) hσr).conj j using 1
    rw [hcut]
    simp [σ₀]
  obtain ⟨w, ⟨J⟩⟩ := exists_arrowHom_iso hX (F ≫ (arrowHom hX x s).obj (hoCat.mk a))
  obtain ⟨φw, hφw, he⟩ :=
    ((readsIdRetract_map (hX := hX) he₀).whiskerLeft F).exists_class J
  obtain ⟨W, inc, prj, hip, rfl⟩ := hsplit hφw
  have he' : (arrowHom hX u s).map (prj ≫ inc) =
      J.inv ≫ F ◁ (arrowHom hX x s).map e ≫ J.hom := by
    rw [he]
    simp
  obtain ⟨G, hG, hG', hGt⟩ := exists_endCorner hX adjf adja _ σ₀ hσ₀ hσ₀' J inc prj hip hφw he'
    (fun v => hfin v)
  have hF := (arrowHom hX u s).map_injective (X := hoCat.mk W) (Y := hoCat.mk W)
  have hmul : ∀ t t', hoCat.homMk (G.obj ((compFunctor (isCompleteNFoldSegal_homSpace hX u x)
      f f f).obj (t, t'))).as = hoCat.homMk (G.obj t).as ≫ hoCat.homMk (G.obj t').as :=
    fun t t' => hF (by
      rw [hGt, Functor.map_comp (arrowHom hX u s) (hoCat.homMk (G.obj t).as), hGt, hGt,
        homMk_compFunctor_obj]
      exact (corner_comp hX _ J inc prj hip he' _ _).symm)
  have hone : hoCat.homMk (G.obj (hoCat.mk ((X.homSpace u x).idHom f))).as = 𝟙 _ := hF (by
    have hid : hoCat.homMk (hoCat.mk ((X.homSpace u x).idHom f)).as = 𝟙 (hoCat.mk f) :=
      hoCat.homMk_idHom f
    rw [hGt, hid]
    simp [← Functor.map_comp, hip])
  obtain ⟨p, r, r', adjr, hr, π, π', adjπ, φ, η', H, hη, hη', hH, himg, himg', hP⟩ :=
    hfac W G hG hG' hmul hone
  refine ⟨p, r, hP, exists_isExactFactor_of_corner hX adjf hf adjr hr h₁ h₂ hic hfin hext adja _
    ((readsIdRetract_map (hX := hX) he₀).comp_self) σ₀ hσ₀ J inc prj hip hφw he' adjπ φ η' hη
    hη' (fun t => ?_) fun t' => ?_⟩
  · obtain ⟨q, rfl⟩ := hoCat.exists_homMk_eq
      (isCompleteNFoldSegal_homSpace hX u x).1.isSegalSpace_zeroSlice t
    obtain ⟨y, hy⟩ := himg (hoCat.mk q)
    exact ⟨hoCat.homMk y.as, ((hGt _).symm.trans (congrArg _ hy.symm)).trans (hH y)⟩
  · obtain ⟨q, rfl⟩ := hoCat.exists_homMk_eq
      (isCompleteNFoldSegal_homSpace hX u p).1.isSegalSpace_zeroSlice t'
    obtain ⟨t, ht⟩ := himg' (hoCat.mk q)
    exact ⟨hoCat.homMk t.as, ((hGt t).symm.trans (congrArg _ ht.symm)).trans (hH (hoCat.mk q))⟩

/-- **An exact factor from factors of the splittings**, sections of factors with endomorphisms
equivalent to those of `f`, and exactness of units after fully faithful whiskering. -/
theorem exists_exactFactor_of_factors {f : (X.homSpace u x).Obj} {g : (X.homSpace x u).Obj}
    (adjf : Bicategory.Adjunction ((arrowHom hX u x).obj (hoCat.mk f))
      ((arrowHom hX x u).obj (hoCat.mk g))) (hf : HasSection hX f g)
    (h₁ : AdmitsAdjointCells (X.cells 1))
    (h₂ : ∀ y z, AdmitsAdjointCells ((X.homSpace y z).cells 1))
    (hic : ∀ {z : X.Obj} (K : (X.homSpace x z).Obj),
      IsIdempotentComplete (hoCat ((X.homSpace x z).homSpace K K)))
    (hfin : ∀ {z : X.Obj} {l l' : (X.homSpace u z).Obj}
      (v : hoCat ((X.homSpace u z).homSpace l l')) (s t : v ⟶ v), s ≫ t = 𝟙 v → t ≫ s = 𝟙 v)
    (hext : ∀ {z : X.Obj} {w : markedObj (n := n + 1) hX u ⟶ markedObj (n := n + 1) hX z}
      {A : markedObj (n := n + 1) hX u ⟶ markedObj (n := n + 1) hX u} {s t : A ≫ w ⟶ w},
      (∀ q : 𝟙 _ ⟶ A, q ▷ w ≫ s = q ▷ w ≫ t) → s = t)
    {a : (X.homSpace x s).Obj} (ha : HasUnitCorner hX a)
    (hsplit : ∀ {w : (X.homSpace u s).Obj} {φ : hoCat.mk w ⟶ hoCat.mk w}, IsIdRetractClass φ →
      ∃ (W : (X.homSpace u s).Obj) (inc : hoCat.mk W ⟶ hoCat.mk w)
        (prj : hoCat.mk w ⟶ hoCat.mk W), inc ≫ prj = 𝟙 _ ∧ prj ≫ inc = φ)
    (P : ∀ p : X.Obj, (X.homSpace u p).Obj → Prop)
    (hfac : ∀ (W : (X.homSpace u s).Obj)
      (G : hoCat ((X.homSpace u x).homSpace f f) ⥤ hoCat ((X.homSpace u s).homSpace W W)),
      G.Full → G.Faithful →
      (∀ t t', hoCat.homMk (G.obj ((compFunctor (isCompleteNFoldSegal_homSpace hX u x) f f f).obj
          (t, t'))).as = hoCat.homMk (G.obj t).as ≫ hoCat.homMk (G.obj t').as) →
      hoCat.homMk (G.obj (hoCat.mk ((X.homSpace u x).idHom f))).as = 𝟙 _ →
      ∃ (p : X.Obj) (r : (X.homSpace u p).Obj) (π : (X.homSpace p s).Obj)
        (φ : (arrowHom hX u p).obj (hoCat.mk r) ≫ (arrowHom hX p s).obj (hoCat.mk π) ≅
          (arrowHom hX u s).obj (hoCat.mk W))
        (H : hoCat ((X.homSpace u p).homSpace r r) ⥤ hoCat ((X.homSpace u s).homSpace W W)),
        P p r ∧ H.Full ∧ H.Faithful ∧ ReadsWhiskering hX φ H ∧
        (∀ t, ∃ y, hoCat.homMk (H.obj y).as = hoCat.homMk (G.obj t).as) ∧
        (∀ y, ∃ t, hoCat.homMk (H.obj y).as = hoCat.homMk (G.obj t).as))
    (hsec : ∀ (p : X.Obj) (r : (X.homSpace u p).Obj), P p r →
      ∀ (K : hoCat ((X.homSpace u x).homSpace f f) ⥤ hoCat ((X.homSpace u p).homSpace r r)),
      K.IsEquivalence →
      (∀ t t', Nonempty (K.obj ((compFunctor (isCompleteNFoldSegal_homSpace hX u x) f f f).obj
          (t, t')) ≅ (compFunctor (isCompleteNFoldSegal_homSpace hX u p) r r r).obj
            (K.obj t, K.obj t'))) →
      Nonempty (K.obj (hoCat.mk ((X.homSpace u x).idHom f)) ≅
        hoCat.mk ((X.homSpace u p).idHom r)) →
      ∃ (r' : (X.homSpace p u).Obj) (_ : Bicategory.Adjunction
          ((arrowHom hX u p).obj (hoCat.mk r)) ((arrowHom hX p u).obj (hoCat.mk r'))),
        HasSection hX r r')
    (hexact : ∀ (p : X.Obj) (r : (X.homSpace u p).Obj) (π : (X.homSpace p s).Obj)
      (π' : (X.homSpace s p).Obj)
      (adjπ : Bicategory.Adjunction ((arrowHom hX p s).obj (hoCat.mk π))
        ((arrowHom hX s p).obj (hoCat.mk π'))), HasPartner hX adjπ.unit →
      ∀ (W : (X.homSpace u s).Obj)
        (φ : (arrowHom hX u p).obj (hoCat.mk r) ≫ (arrowHom hX p s).obj (hoCat.mk π) ≅
          (arrowHom hX u s).obj (hoCat.mk W))
        (H : hoCat ((X.homSpace u p).homSpace r r) ⥤ hoCat ((X.homSpace u s).homSpace W W)),
        H.Full → H.Faithful → ReadsWhiskering hX φ H →
        ∃ η' : (arrowHom hX p s).obj (hoCat.mk π) ≫ (arrowHom hX s p).obj (hoCat.mk π') ⟶ 𝟙 _,
          (arrowHom hX u p).obj (hoCat.mk r) ◁ adjπ.unit ≫ _ ◁ η' = 𝟙 _ ∧
            ReadsIdRetract hX
              ((arrowHom hX u p).obj (hoCat.mk r) ◁ η' ≫ _ ◁ adjπ.unit)) :
    ∃ (p : X.Obj) (r : (X.homSpace u p).Obj), P p r ∧ IsExactFactor hX f r := by
  refine exists_exactFactor_of_hasUnitCorner hX adjf hf h₁ h₂ hic hfin hext ha hsplit P
    fun W G hG hG' hmul hone => ?_
  obtain ⟨p, r, π, φ, H, hP, hF, hF', hH, hi, hi'⟩ := hfac W G hG hG' hmul hone
  obtain ⟨K, hK, hKm, hK₁⟩ := exists_equivalence_of_same_classes hX φ G hmul hone H hH hi hi'
  obtain ⟨r', adjr, hsr⟩ := hsec p r hP K hK hKm hK₁
  obtain ⟨π', adjπ, hu, -⟩ := exists_adjunction_hasPartner hX h₁ h₂ π
  obtain ⟨η', hη, hη'⟩ := hexact p r π π' adjπ hu W φ H hF hF' hH
  exact ⟨p, r, r', adjr, hsr, π, π', adjπ, φ, η', H, hη, hη', hH, hi, hi', hP⟩

end HigherFusion

end
