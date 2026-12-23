import Canon.Lemmas.CategoryTheory.Monoidal.PushCoordinates
import Canon.Lemmas.CategoryTheory.Monoidal.PushFunctor
import Canon.Lemmas.CategoryTheory.Triangulated.SumTriangles
import Mathlib.CategoryTheory.Triangulated.Adjunction

/-!
# Triangles of pushforwards

Let `D` have the convolution product of the objects over a commutative monoid object `U`, and let
all objects over `E` have pushforwards in `D`.  If everything is triangulated, then pushforward
keeps distinguished triangles.  So a triangle over `E` whose first object is given by elements of
its fibre gives a triangle of a pushforward that starts with maps from the unit.  If the elements of
the fibres are the maps from an object, then all cofibres of maps from the unit to pushforwards are
pushforwards.

## Main results

* `CategoryTheory.exists_distinguished_coeff`
* `CategoryTheory.exists_iso_pushFunctor_obj`
-/

universe v₁ v₂ u₁ u₂

noncomputable section

namespace CategoryTheory

open MonoidalCategory CartesianMonoidalCategory GradedSystem Limits Pretriangulated

variable {S : Type u₁} [Category.{v₁} S] {𝒜 : S → Type u₂} [∀ A, Category.{v₂} (𝒜 A)]
  [∀ A, MonoidalCategory (𝒜 A)] [∀ A, SymmetricCategory (𝒜 A)] {F : TensorPullback 𝒜} {U E : S}
  {d : E ⟶ U} [CartesianMonoidalCategory S] [BraidedCategory S] [MonObj U] [IsCommMonObj U]
  {D : Type*} [Category* D] {E' : D ⥤ 𝒜 U} [E'.IsEquivalence] [HasConvolution F U]
  [Preadditive (𝒜 E)] [HasZeroObject (𝒜 E)] [HasShift (𝒜 E) ℤ]
  [∀ n : ℤ, (shiftFunctor (𝒜 E) n).Additive] [Pretriangulated (𝒜 E)]
  [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated D] [HasFiniteBiproducts D] [(E' ⋙ F.map d).CommShift ℤ]
  [(E' ⋙ F.map d).IsTriangulated]

attribute [local instance] Hom.monoid Hom.commMonoid

/-- **Triangles of pushforwards** that start with maps from the unit. -/
theorem exists_distinguished_coeff (hE : ∀ c : 𝒜 E, HasPush F d c E') {p : 𝟙_ S ⟶ E} (w : p ≫ d = 1)
    {c a b : 𝒜 E} {f : c ⟶ a} {q : a ⟶ b} {r : b ⟶ c⟦(1 : ℤ)⟧}
    (hT : Triangle.mk f q r ∈ distTriang (𝒜 E)) {ι : Type*} [Finite ι]
    {u : ι → (𝟙_ (𝒜 (𝟙_ S)) ⟶ (F.map p).obj c)} (hu : ∀ N : D, Function.Bijective
      fun (φ : c ⟶ (F.map d).obj (E'.obj N)) i => u i ≫ (F.map p).map φ) :
    letI := convolution F E'
    ∃ δ, Triangle.mk (biproduct.desc fun i => ((hE a).coeff w (u i ≫ (F.map p).map f) :
      𝟙_ D ⟶ (pushFunctor hE).obj a)) ((pushFunctor hE).map q) δ ∈ distTriang D := by
  let := convolution F E'
  let A := pushAdjunction hE
  let := A.leftAdjointCommShift ℤ
  have := A.commShift_of_rightAdjoint ℤ
  have := A.isTriangulated_leftAdjoint
  have h := exists_distinguished_desc (fun N => (hE c).bijective_coeff_comp w u (hu N))
    ((pushFunctor hE).map_distinguished _ hT)
  have h' := funext fun i => coeff_comp_pushFunctor_map hE w (u i) f
  exact cast (congrArg (fun g => ∃ δ, Triangle.mk (biproduct.desc g) _ δ ∈ distTriang D) h') h

/-- **Cofibres of maps from the unit** to a pushforward are pushforwards, if vectors of the fibre
are maps from an object. -/
theorem exists_iso_pushFunctor_obj (hE : ∀ c : 𝒜 E, HasPush F d c E') {p : 𝟙_ S ⟶ E}
    (w : p ≫ d = 1) {s : 𝒜 E} {u : 𝟙_ (𝒜 (𝟙_ S)) ⟶ (F.map p).obj s}
    (hu : ∀ M : 𝒜 E, Function.Bijective fun φ : s ⟶ M => u ≫ (F.map p).map φ)
    {c : 𝒜 E} {ι : Type*} [Finite ι] (v : ι → (𝟙_ (𝒜 (𝟙_ S)) ⟶ (F.map p).obj c)) {K : D}
    {q : (pushFunctor hE).obj c ⟶ K} (hq : letI := convolution F E'
      ∃ δ, Triangle.mk (biproduct.desc fun i => ((hE c).coeff w (v i) :
        𝟙_ D ⟶ (pushFunctor hE).obj c)) q δ ∈ distTriang D) :
    ∃ (a : 𝒜 E) (f : c ⟶ a) (i : (pushFunctor hE).obj a ≅ K),
      (pushFunctor hE).map f ≫ i.hom = q := by
  let := convolution F E'
  choose φ hφ using fun i => (hu c).2 (v i)
  obtain ⟨a, f, r, hT⟩ := distinguished_cocone_triangle (biproduct.desc φ)
  have hv (i) {M : 𝒜 E} (ψ : (⨁ fun _ : ι => s) ⟶ M) :
      (u ≫ (F.map p).map (biproduct.ι (fun _ => s) i)) ≫ (F.map p).map ψ =
        u ≫ (F.map p).map (biproduct.ι (fun _ => s) i ≫ ψ) := by
    rw [Category.assoc, Functor.map_comp]
  have h₁ (i) : (u ≫ (F.map p).map (biproduct.ι (fun _ => s) i)) ≫
      (F.map p).map (biproduct.desc φ) = v i := by
    rw [hv, biproduct.ι_desc]
    exact hφ i
  obtain ⟨δ, h⟩ := exists_distinguished_coeff hE w hT (ι := ι) fun N => by
    refine ⟨fun ψ ψ' h => biproduct.hom_ext' _ _ fun i => (hu _).1 ?_, fun x => ?_⟩
    · exact (hv i ψ).symm.trans ((congrFun h i).trans (hv i ψ'))
    · choose ψ hψ using fun i => (hu _).2 (x i)
      refine ⟨biproduct.desc ψ, funext fun i => (hv i _).trans ?_⟩
      rw [biproduct.ι_desc]
      exact hψ i
  simp only [h₁] at h
  obtain ⟨δ', h'⟩ := hq
  let e := isoTriangleOfIso₁₂ _ _ h h' (Iso.refl _) (Iso.refl _)
    ((Category.comp_id _).trans (Category.id_comp _).symm)
  exact ⟨a, f, Triangle.π₃.mapIso e, e.hom.comm₂.trans (Category.id_comp q)⟩

end CategoryTheory

end
