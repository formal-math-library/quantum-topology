/-
Thickenings of the joint point of an algebra over a reduced algebra and a chosen generator of it.
-/
import Canon.Lemmas.DerivedGeometry.ReducedPoints.Algebra
import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.CategoryTheory.Comma.Over.Basic
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.RingTheory.TensorProduct.Finite

/-!
# Thickenings of joint points

Fix a map `π : P → R` of `k`-algebras. An algebra `B` over `R` and `P` have the joint point
`B ⊗ P → R`, and its `m`-th thickening is the quotient of `B ⊗ P` by the `m`-th power of the
kernel. When `R` is reduced and `π` is surjective the reduced quotient of a thickening is `R`, so
both `B` and the thickening of `π` alone map to one algebra with the same reduced points, naturally
in `B`.

## Main definitions

* `ReducedPoints.Thickening`: the thickening of the joint point.
* `ReducedPoints.generatorThickening`: the thickening of `π` alone.
* `ReducedPoints.thickeningFunctor`, with `toThickeningNatTrans`, `fromGeneratorNatTrans` and
  `thickeningProjNatTrans`: the natural maps on algebras over `R`.

## Main results

* `ReducedPoints.nilradical_thickening`: the nilradical of a thickening is the kernel to `R`.
* `ReducedPoints.reducedEquiv`: its reduced quotient is `R`.
* `ReducedPoints.exists_thickening_lift`: a joint map killing the kernel up to nilpotents factors
  through a thickening.
-/

open TensorProduct CategoryTheory

namespace ReducedPoints

variable {k : Type*} [CommRing k] {B B' B'' P R C : Type*} [CommRing B] [Algebra k B]
  [CommRing B'] [Algebra k B'] [CommRing B''] [Algebra k B''] [CommRing P] [Algebra k P]
  [CommRing R] [Algebra k R] [CommRing C] [Algebra k C]
  (g : B →ₐ[k] R) (g' : B' →ₐ[k] R) (π : P →ₐ[k] R)

/-- The joint point of two algebras over `R`. -/
noncomputable abbrev jointPoint : B ⊗[k] P →ₐ[k] R :=
  Algebra.TensorProduct.productMap g π

/-- The `m`-th thickening of the joint point of `g` and `π`. -/
abbrev Thickening (m : ℕ) : Type _ :=
  (B ⊗[k] P) ⧸ (RingHom.ker (jointPoint g π) ^ m)

/-- The `m`-th thickening of `π` alone. -/
abbrev generatorThickening (m : ℕ) : Type _ :=
  P ⧸ (RingHom.ker π ^ m)

/-- The inclusion of the algebra over `R` into a thickening. -/
noncomputable def inclLeft (m : ℕ) : B →ₐ[k] Thickening g π m :=
  (Ideal.Quotient.mkₐ k _).comp Algebra.TensorProduct.includeLeft

/-- The map of the thickening of `π` alone into a thickening. -/
noncomputable def inclRight (m : ℕ) : generatorThickening π m →ₐ[k] Thickening g π m :=
  Ideal.quotientMapₐ _ Algebra.TensorProduct.includeRight <| Ideal.map_le_iff_le_comap.mp <| by
    rw [Ideal.map_pow]
    exact Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.mpr fun p hp => by
      simpa [RingHom.mem_ker] using hp) m

/-- The projection between thickenings. -/
noncomputable def thickeningProj {m n : ℕ} (h : n ≤ m) : Thickening g π m →ₐ[k] Thickening g π n :=
  Ideal.Quotient.factorₐ k (Ideal.pow_le_pow_right h)

/-- The point of `R` of a positive thickening. -/
noncomputable def thickeningPoint {m : ℕ} (hm : m ≠ 0) : Thickening g π m →ₐ[k] R :=
  Ideal.Quotient.liftₐ _ (jointPoint g π) fun _ hx => Ideal.pow_le_self hm hx

/-- The point of `R` of a positive thickening of `π` alone. -/
noncomputable def generatorPoint {m : ℕ} (hm : m ≠ 0) : generatorThickening π m →ₐ[k] R :=
  Ideal.Quotient.liftₐ _ π fun _ hx => Ideal.pow_le_self hm hx

/-- The point of a thickening is the joint point on classes. -/
@[simp]
theorem thickeningPoint_mk {m : ℕ} (hm : m ≠ 0) (x : B ⊗[k] P) :
    thickeningPoint g π hm (Ideal.Quotient.mk _ x) = jointPoint g π x :=
  rfl

/-- The point of a thickening of `π` alone is `π` on classes. -/
@[simp]
theorem generatorPoint_mk {m : ℕ} (hm : m ≠ 0) (p : P) :
    generatorPoint π hm (Ideal.Quotient.mk _ p) = π p :=
  rfl

/-- The inclusion of the algebra over `R`, on elements. -/
@[simp]
theorem inclLeft_apply (m : ℕ) (b : B) :
    inclLeft g π m b = Ideal.Quotient.mk _ (b ⊗ₜ 1) :=
  rfl

/-- The inclusion of the thickening of `π` alone, on classes. -/
@[simp]
theorem inclRight_mk (m : ℕ) (p : P) :
    inclRight g π m (Ideal.Quotient.mk _ p) = Ideal.Quotient.mk _ (1 ⊗ₜ p) :=
  rfl

/-- The point of a thickening restricts to `g`. -/
theorem thickeningPoint_comp_inclLeft {m : ℕ} (hm : m ≠ 0) :
    (thickeningPoint g π hm).comp (inclLeft g π m) = g :=
  AlgHom.ext fun b => by simp

/-- The point of a thickening restricts to that of the thickening of `π`. -/
theorem thickeningPoint_comp_inclRight {m : ℕ} (hm : m ≠ 0) :
    (thickeningPoint g π hm).comp (inclRight g π m) = generatorPoint π hm :=
  Ideal.Quotient.algHom_ext k <| AlgHom.ext fun p => by
    simp

/-- The projection keeps the point. -/
theorem thickeningPoint_comp_proj {m n : ℕ} (hn : n ≠ 0) (h : n ≤ m) :
    (thickeningPoint g π hn).comp (thickeningProj g π h) =
      thickeningPoint g π (by omega : m ≠ 0) :=
  Ideal.Quotient.algHom_ext k <| AlgHom.ext fun _ => rfl

/-- The map of thickenings induced by a map over `R`. -/
noncomputable def thickeningMap (f : B →ₐ[k] B') (hf : g'.comp f = g) (m : ℕ) :
    Thickening g π m →ₐ[k] Thickening g' π m :=
  Ideal.quotientMapₐ _ (Algebra.TensorProduct.map f (AlgHom.id k P)) <|
    Ideal.map_le_iff_le_comap.mp <| by
      rw [Ideal.map_pow]
      refine Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.mpr fun x hx => ?_) m
      have h : (jointPoint g' π).comp (Algebra.TensorProduct.map f (AlgHom.id k P)) =
          jointPoint g π :=
        Algebra.TensorProduct.ext' fun b p => by simp [← hf]
      exact (AlgHom.congr_fun h x).trans hx

/-- The induced map, on classes. -/
@[simp]
theorem thickeningMap_mk (f : B →ₐ[k] B') (hf : g'.comp f = g) (m : ℕ) (x : B ⊗[k] P) :
    thickeningMap g g' π f hf m (Ideal.Quotient.mk _ x) =
      Ideal.Quotient.mk _ (Algebra.TensorProduct.map f (AlgHom.id k P) x) :=
  rfl

/-- The induced map is natural for the inclusions. -/
theorem thickeningMap_comp_inclLeft (f : B →ₐ[k] B') (hf : g'.comp f = g) (m : ℕ) :
    (thickeningMap g g' π f hf m).comp (inclLeft g π m) = (inclLeft g' π m).comp f :=
  AlgHom.ext fun b => by simp

/-- The induced map is natural for the maps from the thickening of `π`. -/
theorem thickeningMap_comp_inclRight (f : B →ₐ[k] B') (hf : g'.comp f = g) (m : ℕ) :
    (thickeningMap g g' π f hf m).comp (inclRight g π m) = inclRight g' π m :=
  Ideal.Quotient.algHom_ext k <| AlgHom.ext fun p => by simp

/-- The induced map commutes with the projections. -/
theorem thickeningMap_comp_proj (f : B →ₐ[k] B') (hf : g'.comp f = g) {m n : ℕ} (h : n ≤ m) :
    (thickeningMap g g' π f hf n).comp (thickeningProj g π h) =
      (thickeningProj g' π h).comp (thickeningMap g g' π f hf m) :=
  Ideal.Quotient.algHom_ext k <| AlgHom.ext fun _ => rfl

/-- The induced map keeps the point. -/
theorem thickeningPoint_comp_map (f : B →ₐ[k] B') (hf : g'.comp f = g) {m : ℕ} (hm : m ≠ 0) :
    (thickeningPoint g' π hm).comp (thickeningMap g g' π f hf m) = thickeningPoint g π hm :=
  Ideal.Quotient.algHom_ext k <| Algebra.TensorProduct.ext' fun b p => by
    simp [← hf]

/-- Over a reduced algebra the nilradical of a thickening is the kernel of its point. -/
theorem nilradical_thickening [IsReduced R] {m : ℕ} (hm : m ≠ 0) :
    nilradical (Thickening g π m) = RingHom.ker (thickeningPoint g π hm) := by
  refine le_antisymm (fun x hx => ?_) fun x hx => ?_
  · exact ((mem_nilradical.mp hx).map (thickeningPoint g π hm)).eq_zero
  · obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    refine mem_nilradical.mpr ⟨m, ?_⟩
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.pow_mem_pow (show y ∈ RingHom.ker (jointPoint g π) from hx) m

/-- The point of a thickening is surjective when `π` is. -/
theorem thickeningPoint_surjective (hπ : Function.Surjective π) {m : ℕ} (hm : m ≠ 0) :
    Function.Surjective (thickeningPoint g π hm) := fun r => by
  obtain ⟨p, rfl⟩ := hπ r
  exact ⟨Ideal.Quotient.mk _ (1 ⊗ₜ p), by simp⟩

/-- The reduced quotient of a thickening is `R`. -/
noncomputable def reducedEquiv [IsReduced R] (hπ : Function.Surjective π) {m : ℕ} (hm : m ≠ 0) :
    (Thickening g π m ⧸ nilradical (Thickening g π m)) ≃ₐ[k] R :=
  (Ideal.quotientEquivAlgOfEq k (nilradical_thickening g π hm)).trans
    (Ideal.quotientKerAlgEquivOfSurjective (thickeningPoint_surjective g π hπ hm))

/-- Over a Noetherian joint algebra a pair of maps that sends the kernel to nilpotent elements
factors through a thickening. -/
theorem exists_thickening_lift [IsNoetherianRing (B ⊗[k] P)] (f : B →ₐ[k] C) (p : P →ₐ[k] C)
    (h : RingHom.ker (jointPoint g π) ≤
      (nilradical C).comap (Algebra.TensorProduct.productMap f p)) :
    ∃ (m : ℕ) (hN : RingHom.ker π ^ m ≤ RingHom.ker p) (φ : Thickening g π m →ₐ[k] C),
      φ.comp (inclLeft g π m) = f ∧
        φ.comp (inclRight g π m) = Ideal.Quotient.liftₐ _ p hN := by
  obtain ⟨N, hN⟩ := exists_pow_map_eq_bot (IsNoetherian.noetherian _)
    (Algebra.TensorProduct.productMap f p) h
  have hker := (Ideal.map_eq_bot_iff_le_ker _).mp hN
  have hp : RingHom.ker π ^ N ≤ RingHom.ker p := fun x hx => by
    have h₁ : (RingHom.ker π).map (Algebra.TensorProduct.includeRight : P →ₐ[k] B ⊗[k] P) ≤
        RingHom.ker (jointPoint g π) :=
      Ideal.map_le_iff_le_comap.mpr fun y hy => by simpa [RingHom.mem_ker] using hy
    have h₂ := (Ideal.pow_right_mono h₁ N) (Ideal.map_pow
      (Algebra.TensorProduct.includeRight : P →ₐ[k] B ⊗[k] P) (RingHom.ker π) N ▸
        Ideal.mem_map_of_mem _ hx)
    simpa [RingHom.mem_ker] using hker h₂
  refine ⟨N, hp, Ideal.Quotient.liftₐ _ (Algebra.TensorProduct.productMap f p) hker,
    AlgHom.ext fun b => (show Algebra.TensorProduct.productMap f p (b ⊗ₜ 1) = f b by simp),
    Ideal.Quotient.algHom_ext k <| AlgHom.ext fun y =>
      (show Algebra.TensorProduct.productMap f p (1 ⊗ₜ y) = p y by simp)⟩

section Functor

universe u

variable {k : Type u} [CommRing k] {P R : CommAlgCat.{u} k} (π : P ⟶ R)

/-- A map over `R` commutes with the points. -/
theorem overHom_comp {B B' : Over R} (f : B ⟶ B') : B'.hom.hom.comp f.left.hom = B.hom.hom :=
  congrArg CommAlgCat.Hom.hom (Over.w f)

/-- The thickening of an algebra over `R`, as an algebra over `R`. -/
noncomputable abbrev thickeningObj {m : ℕ} (hm : m ≠ 0) (B : Over R) : Over R :=
  Over.mk (CommAlgCat.ofHom (thickeningPoint B.hom.hom π.hom hm))

/-- The thickenings, as endofunctors of the algebras over `R`. -/
noncomputable def thickeningFunctor {m : ℕ} (hm : m ≠ 0) : Over R ⥤ Over R where
  obj B := thickeningObj π hm B
  map {B B'} f := Over.homMk
    (CommAlgCat.ofHom (thickeningMap B.hom.hom B'.hom.hom π.hom f.left.hom
      (overHom_comp f) m))
    (CommAlgCat.hom_ext (thickeningPoint_comp_map B.hom.hom B'.hom.hom π.hom f.left.hom
      (overHom_comp f) hm))
  map_id B := by
    apply Over.OverMorphism.ext
    apply CommAlgCat.hom_ext
    refine Ideal.Quotient.algHom_ext k (Algebra.TensorProduct.ext' fun b p => ?_)
    simp
  map_comp {B B' B''} f f' := by
    apply Over.OverMorphism.ext
    apply CommAlgCat.hom_ext
    refine Ideal.Quotient.algHom_ext k (Algebra.TensorProduct.ext' fun b p => ?_)
    simp

/-- An algebra over `R` maps naturally to its thickenings. -/
noncomputable def toThickeningNatTrans {m : ℕ} (hm : m ≠ 0) :
    𝟭 (Over R) ⟶ thickeningFunctor π hm where
  app B := Over.homMk (V := thickeningObj π hm B) (CommAlgCat.ofHom (inclLeft B.hom.hom π.hom m))
    (CommAlgCat.hom_ext (thickeningPoint_comp_inclLeft _ _ hm))
  naturality {B B'} f := Over.OverMorphism.ext <| CommAlgCat.hom_ext
    (thickeningMap_comp_inclLeft B.hom.hom B'.hom.hom π.hom f.left.hom
      (overHom_comp f) m).symm

/-- The thickening of `π` alone maps naturally to the thickenings. -/
noncomputable def fromGeneratorNatTrans {m : ℕ} (hm : m ≠ 0) :
    (Functor.const (Over R)).obj (Over.mk (CommAlgCat.ofHom (generatorPoint π.hom hm))) ⟶
      thickeningFunctor π hm where
  app B := Over.homMk (V := thickeningObj π hm B) (CommAlgCat.ofHom (inclRight B.hom.hom π.hom m))
    (CommAlgCat.hom_ext (thickeningPoint_comp_inclRight _ _ hm))
  naturality {B B'} f := Over.OverMorphism.ext <| CommAlgCat.hom_ext
    (thickeningMap_comp_inclRight B.hom.hom B'.hom.hom π.hom f.left.hom
      (overHom_comp f) m).symm

/-- The projections between thickenings, natural in the algebra over `R`. -/
noncomputable def thickeningProjNatTrans {m n : ℕ} (hn : n ≠ 0) (h : n ≤ m) :
    thickeningFunctor π (by omega : m ≠ 0) ⟶ thickeningFunctor π hn where
  app B := Over.homMk (U := thickeningObj π (by omega : m ≠ 0) B) (V := thickeningObj π hn B)
    (CommAlgCat.ofHom (thickeningProj B.hom.hom π.hom h))
    (CommAlgCat.hom_ext (thickeningPoint_comp_proj _ _ hn h))
  naturality {B B'} f := Over.OverMorphism.ext <| CommAlgCat.hom_ext
    (thickeningMap_comp_proj B.hom.hom B'.hom.hom π.hom f.left.hom
      (overHom_comp f) h).symm

end Functor

end ReducedPoints
