import Canon.Lemmas.DerivedGeometry.Postnikov.Truncation

/-!
# Functoriality of Postnikov towers and their squares

A map of connective commutative dg algebras carries the kernels of the Postnikov stages, the top
cycles and the augmentation ideals into those of the target, so stages, steps and the square-zero
squares of the steps are functors.

## Main definitions

* `DerivedGeometry.DGQuotient.quotientNat`: the map of quotients.
* `DerivedGeometry.SquareZeroIdeals.coverNat`, `baseNat`: the maps of squares.
* `DerivedGeometry.postnikovNat`: the map of stages.
-/

universe u

open CategoryTheory DirectSum

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k] {A A' A'' : CommDGAlgCat.{u} k}

/-- Equal maps of algebras. -/
theorem hom_ext_apply {f g : A ⟶ A'} (h : ∀ x, f.hom.toAlgHom x = g.hom.toAlgHom x) : f = g :=
  ObjectProperty.hom_ext _ (DGAlgCat.Hom.ext (AlgHom.ext h))

namespace DGQuotient

variable {I : TwoSidedIdeal A.obj.carrier} {I' : TwoSidedIdeal A'.obj.carrier}

/-- The map of quotients of a map that carries the ideal into the ideal. -/
def quotientNat (h : IsDGIdeal A.obj I) (h' : IsDGIdeal A'.obj I') (f : A ⟶ A')
    (hf : ∀ x ∈ I, f.hom.toAlgHom x ∈ I') : commQuotient h ⟶ commQuotient h' :=
  desc h (f ≫ commQuotientMap h') fun x hx => commQuotientMap_eq_zero_iff.2 (hf x hx)

/-- The map of quotients commutes with the quotient maps. -/
@[reassoc (attr := simp)]
theorem commQuotientMap_quotientNat (h : IsDGIdeal A.obj I) (h' : IsDGIdeal A'.obj I')
    (f : A ⟶ A') (hf : ∀ x ∈ I, f.hom.toAlgHom x ∈ I') :
    commQuotientMap h ≫ quotientNat h h' f hf = f ≫ commQuotientMap h' :=
  commQuotientMap_desc _ _

/-- Maps out of a quotient are equal when they are after the quotient map. -/
theorem hom_ext {h : IsDGIdeal A.obj I} {f g : commQuotient h ⟶ A''}
    (e : commQuotientMap h ≫ f = commQuotientMap h ≫ g) : f = g :=
  hom_ext_apply fun q => by
    obtain ⟨x, rfl⟩ := commQuotientMap_surjective q
    exact congrArg (fun F : A ⟶ A'' => F.hom.toAlgHom x) e

end DGQuotient

open DGQuotient OddExtension Twist

/-- A map of algebras carries a homogeneous ideal into one when it does so in each degree. -/
theorem map_mem_homogeneousIdeal {F : ℤ → Submodule k A.obj.carrier}
    {hl : ∀ ⦃i j : ℤ⦄ ⦃a x⦄, a ∈ A.obj.deg i → x ∈ F j → a * x ∈ F (i + j)}
    {hr : ∀ ⦃i j : ℤ⦄ ⦃a x⦄, a ∈ A.obj.deg i → x ∈ F j → x * a ∈ F (j + i)}
    {F' : ℤ → Submodule k A'.obj.carrier}
    {hl' : ∀ ⦃i j : ℤ⦄ ⦃a x⦄, a ∈ A'.obj.deg i → x ∈ F' j → a * x ∈ F' (i + j)}
    {hr' : ∀ ⦃i j : ℤ⦄ ⦃a x⦄, a ∈ A'.obj.deg i → x ∈ F' j → x * a ∈ F' (j + i)}
    (hF : ∀ i, F i ≤ A.obj.deg i) (f : A ⟶ A')
    (h : ∀ i, ∀ x ∈ F i, f.hom.toAlgHom x ∈ F' i) (x : A.obj.carrier)
    (hx : x ∈ homogeneousIdeal F hl hr) : f.hom.toAlgHom x ∈ homogeneousIdeal F' hl' hr' := by
  classical
  rw [← sum_support_decompose A.obj.deg x, map_sum]
  exact sum_mem fun i _ =>
    mem_homogeneousIdeal_of_mem (h i _ (component_mem_of_mem_homogeneousIdeal hF hx i))

namespace SquareZeroIdeals

variable {S : SquareZeroIdeals A} {S' : SquareZeroIdeals A'} (f : A ⟶ A')
  (hker : ∀ x ∈ S.ker, f.hom.toAlgHom x ∈ S'.ker)

/-- The map of covers. -/
def coverNat : S.cover ⟶ S'.cover :=
  ObjectProperty.homMk
    { toAlgHom := AlgHom.ofLinearMap
        { toFun := fun c => S'.coverMk (f.hom.toAlgHom (S.coverVal c).fst)
            (f.hom.toAlgHom (S.coverVal c).snd) (hker _ (S.coverVal_snd_mem c))
          map_add' := fun c c' => S'.cover_ext
            (map_add f.hom.toAlgHom (S.coverVal c).fst (S.coverVal c').fst)
            (map_add f.hom.toAlgHom (S.coverVal c).snd (S.coverVal c').snd)
          map_smul' := fun r c => S'.cover_ext
            (map_smul f.hom.toAlgHom r (S.coverVal c).fst)
            (map_smul f.hom.toAlgHom r (S.coverVal c).snd) }
        (S'.cover_ext (map_one f.hom.toAlgHom) (map_zero f.hom.toAlgHom))
        fun c c' => S'.cover_ext
          (map_mul f.hom.toAlgHom (S.coverVal c).fst (S.coverVal c').fst)
          (by
            show f.hom.toAlgHom ((S.coverVal c).snd * (S.coverVal c').fst +
              twist A.obj (S.coverVal c).fst * (S.coverVal c').snd) = _
            rw [map_add, map_mul, map_mul, map_twist f.hom]
            rfl)
      map_mem := fun hc => ⟨f.hom.map_mem hc.1, f.hom.map_mem hc.2⟩
      map_d := fun c => S'.cover_ext
        (by
          show f.hom.toAlgHom (A.obj.d (S.coverVal c).fst + 1 * (S.coverVal c).snd) =
            A'.obj.d (f.hom.toAlgHom (S.coverVal c).fst) + 1 * f.hom.toAlgHom (S.coverVal c).snd
          rw [map_add, map_mul, map_one, f.hom.map_d])
        (by
          show f.hom.toAlgHom (-A.obj.d (S.coverVal c).snd) =
            -A'.obj.d (f.hom.toAlgHom (S.coverVal c).snd)
          rw [map_neg, f.hom.map_d]) }

/-- The coefficients of an image in the cover. -/
theorem coverVal_coverNat (c : S.cover.obj.carrier) :
    S'.coverVal ((coverNat f hker).hom.toAlgHom c) =
      mk' (f.hom.toAlgHom (S.coverVal c).fst) (f.hom.toAlgHom (S.coverVal c).snd) :=
  rfl

/-- The maps of covers commute with the inclusions. -/
@[reassoc]
theorem incl_coverNat : S.incl ≫ coverNat f hker = f ≫ S'.incl :=
  hom_ext_apply fun _ => S'.cover_ext rfl (map_zero f.hom.toAlgHom)

/-- The maps of covers commute with the quotient maps. -/
@[reassoc]
theorem coverNat_toQuot : coverNat f hker ≫ S'.toQuot =
    S.toQuot ≫ quotientNat S.isDGIdeal_ker S'.isDGIdeal_ker f hker :=
  hom_ext_apply fun _ => rfl

variable (hann : ∀ x ∈ S.ann, f.hom.toAlgHom x ∈ S'.ann)

/-- The map of bases. -/
def baseNat : S.base ⟶ S'.base :=
  quotientNat S.isDGIdeal_coverAnn S'.isDGIdeal_coverAnn (coverNat f hker) fun c hc => by
    rw [mem_coverAnn] at hc ⊢
    exact ⟨hann _ hc.1, (congrArg f.hom.toAlgHom hc.2).trans (map_zero _)⟩

/-- The maps of bases commute with the projections of the covers. -/
@[reassoc]
theorem toBase_baseNat : S.toBase ≫ baseNat f hker hann = coverNat f hker ≫ S'.toBase :=
  commQuotientMap_quotientNat _ _ _ _

/-- The maps of bases commute with the zero sections. -/
@[reassoc]
theorem bottom_baseNat : S.bottom ≫ baseNat f hker hann =
    quotientNat S.isDGIdeal_ann S'.isDGIdeal_ann f hann ≫ S'.bottom :=
  DGQuotient.hom_ext (hom_ext_apply fun a => by
    show S'.toBase.hom.toAlgHom ((coverNat f hker).hom.toAlgHom (S.incl.hom.toAlgHom a)) =
      S'.toBase.hom.toAlgHom (S'.incl.hom.toAlgHom (f.hom.toAlgHom a))
    exact congrArg _ (congrArg (fun F : A ⟶ S'.cover => F.hom.toAlgHom a) (incl_coverNat f hker)))

end SquareZeroIdeals

section Tower

variable (hA : ∀ i < 0, A.obj.deg i = ⊥) (hA' : ∀ i < 0, A'.obj.deg i = ⊥) (f : A ⟶ A')

/-- Kernels of stages go to kernels of stages. -/
theorem map_mem_postnikovDeg (n : ℕ) (i : ℤ) (x : A.obj.carrier)
    (hx : x ∈ postnikovDeg A n i) : f.hom.toAlgHom x ∈ postnikovDeg A' n i := by
  rcases lt_trichotomy i (n : ℤ) with hi | rfl | hi
  · rw [eq_zero_of_mem_postnikovDeg hi hx, map_zero]
    exact zero_mem _
  · rw [postnikovDeg_self] at hx ⊢
    obtain ⟨w, hw, rfl⟩ := hx
    exact ⟨_, f.hom.map_mem hw, (f.hom.map_d w).symm⟩
  · rw [postnikovDeg_of_lt hi] at hx ⊢
    exact f.hom.map_mem hx

/-- The map of stages. -/
def postnikovNat (n : ℕ) : postnikov hA n ⟶ postnikov hA' n :=
  quotientNat _ _ f (map_mem_homogeneousIdeal (postnikovDeg_le n) f (map_mem_postnikovDeg f n))

/-- The maps of stages commute with the maps from the algebras. -/
@[reassoc]
theorem postnikovMap_postnikovNat (n : ℕ) :
    postnikovMap hA n ≫ postnikovNat hA hA' f n = f ≫ postnikovMap hA' n :=
  commQuotientMap_quotientNat _ _ _ _

/-- The maps of stages commute with the steps. -/
@[reassoc]
theorem postnikovNat_step (n : ℕ) :
    postnikovNat hA hA' f (n + 1) ≫ postnikovStep hA' n =
      postnikovStep hA n ≫ postnikovNat hA hA' f n :=
  DGQuotient.hom_ext (hom_ext_apply fun _ => rfl)

/-- The identity gives the identity of stages. -/
theorem postnikovNat_id (n : ℕ) : postnikovNat hA hA (𝟙 A) n = 𝟙 _ :=
  DGQuotient.hom_ext (hom_ext_apply fun _ => rfl)

/-- The maps of stages compose. -/
theorem postnikovNat_comp (hA'' : ∀ i < 0, A''.obj.deg i = ⊥) (g : A' ⟶ A'') (n : ℕ) :
    postnikovNat hA hA'' (f ≫ g) n = postnikovNat hA hA' f n ≫ postnikovNat hA' hA'' g n :=
  DGQuotient.hom_ext (hom_ext_apply fun _ => rfl)

/-- The maps of stages keep the top cycles. -/
theorem map_mem_postnikovSquareZero_ker (n : ℕ) (x : (postnikov hA (n + 1)).obj.carrier)
    (hx : x ∈ (postnikovSquareZero hA n).ker) :
    (postnikovNat hA hA' f (n + 1)).hom.toAlgHom x ∈ (postnikovSquareZero hA' n).ker := by
  refine map_mem_homogeneousIdeal (hl := mul_mem_topCycles hA n) (hr := mul_mem_topCycles' hA n)
    (hl' := mul_mem_topCycles hA' n) (hr' := mul_mem_topCycles' hA' n) (topCycles_le hA n) _ (fun i y hy => ?_) x hx
  obtain rfl | ⟨rfl, hd⟩ := mem_topCycles hA hy
  · rw [map_zero]
    exact zero_mem _
  · rw [topCycles, if_pos rfl]
    exact ⟨(postnikovNat hA hA' f (n + 1)).hom.map_mem (topCycles_le hA n _ hy), by
      rw [SetLike.mem_coe, LinearMap.mem_ker, ← (postnikovNat hA hA' f (n + 1)).hom.map_d, hd,
        map_zero]⟩

/-- The maps of stages keep the augmentation ideals. -/
theorem map_mem_postnikovSquareZero_ann (n : ℕ) (x : (postnikov hA (n + 1)).obj.carrier)
    (hx : x ∈ (postnikovSquareZero hA n).ann) :
    (postnikovNat hA hA' f (n + 1)).hom.toAlgHom x ∈ (postnikovSquareZero hA' n).ann := by
  refine map_mem_homogeneousIdeal (hl := mul_mem_augmentationDeg hA (n + 1))
    (hr := mul_mem_augmentationDeg' hA (n + 1)) (hl' := mul_mem_augmentationDeg hA' (n + 1))
    (hr' := mul_mem_augmentationDeg' hA' (n + 1)) (augmentationDeg_le hA (n + 1)) _ (fun i y hy => ?_) x hx
  unfold augmentationDeg at hy ⊢
  split_ifs at hy ⊢ with h
  · obtain ⟨w, hw, rfl⟩ := hy
    exact ⟨_, (postnikovNat hA hA' f (n + 1)).hom.map_mem hw,
      ((postnikovNat hA hA' f (n + 1)).hom.map_d w).symm⟩
  · exact (postnikovNat hA hA' f (n + 1)).hom.map_mem hy

end Tower

end DerivedGeometry

end
