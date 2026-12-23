import Canon.AlgebraicTopology.Spectrum.Symmetric.Linearization
import Canon.AlgebraicTopology.Spectrum.Symmetric.Sequence
import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.HomologyZero
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Nondegenerate

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open MonoidalRightAction AlgebraicTopology

namespace ReducedLinearization

/-- Change of coefficients `A[K] → B[K]`, `Σ aᵢ xᵢ ↦ Σ φ(aᵢ) xᵢ`, along `φ : A →+ B`.
Catalogue: ht-def-symmetric-spectrum-with-values-in-a-simplicial-category-topo. -/
noncomputable def mapCoeff {A B : Type u} [AddCommGroup A] [AddCommGroup B] (φ : A →+ B)
    {K : Type u} (k₀ : K) : ReducedLinearization A K k₀ →+ ReducedLinearization B K k₀ :=
  QuotientAddGroup.map _ _ (Finsupp.mapRange.addMonoidHom φ) (by
    rintro _ ⟨a, rfl⟩
    exact ⟨φ a, by simp⟩)

end ReducedLinearization

namespace CategoryTheory.SymmetricSpectrumIn

variable {C : Type*} [Category C] [HasTerminal C] [MonoidalRightAction SSet.{u} C]

/-- The constant spectrum at the terminal object is a symmetric spectrum in any `C`.
Catalogue: ht-def-symmetric-spectrum-with-values-in-a-simplicial-category-topo. -/
theorem nonempty_terminal : Nonempty (SymmetricSpectrumIn.{u} C) :=
  ⟨{ X := fun _ => ⊤_ C
     base := fun _ => 𝟙 _
     act := fun _ => 1
     act_base := fun _ _ => terminal.hom_ext _ _
     σ := fun _ => terminal.from _
     σ_base := fun _ => terminal.hom_ext _ _
     σ_boundary := fun _ => terminal.hom_ext _ _
     equivariant := fun _ _ _ _ => terminal.hom_ext _ _ }⟩

/-- `σₙ` restricted to a vertex of `∂Δ[1]` is constant at the basepoint of `Xₙ₊₁`.
Catalogue: ht-def-symmetric-spectrum-with-values-in-a-simplicial-category-topo. -/
theorem σ_vertex (E : SymmetricSpectrumIn.{u} C) (n : ℕ) (j : 𝟙_ SSet.{u} ⟶ _) :
    (E.X n ⊴ᵣ (j ≫ (SSet.boundary.{u} 1).ι)) ≫ E.σ n = terminal.from _ ≫ E.base (n + 1) := by
  rw [actionHomRight_comp, Category.assoc, E.σ_boundary, ← Category.assoc, terminal.comp_from]

/-- Permuting the sphere coordinates of `σᵐ` by `τ` is the block permutation `1 × τ` on `Xₙ₊ₘ`.
Catalogue: ht-def-symmetric-spectrum-with-values-in-a-simplicial-category-topo. -/
theorem iterStructureMap_cubeAct (E : SymmetricSpectrumIn.{u} C) (n m : ℕ)
    (τ : Equiv.Perm (Fin m)) :
    (E.X n ⊴ᵣ (SSet.cubeAct m τ).hom) ≫ iterStructureMap E.σ n m =
      iterStructureMap E.σ n m ≫ (E.act (n + m) (Equiv.Perm.blockSum n m (1, τ))).hom := by
  have h := E.equivariant n m 1 τ
  rwa [map_one, show ((1 : Aut (E.X n)).hom) = 𝟙 _ from rfl, id_actionHomLeft,
    Category.id_comp] at h

/-- For `C = SSet` (self-action) the categorical `σᵐ : Xₙ ⊙ Δ[1]ᵐ → Xₙ₊ₘ` is, on
simplices, the iterated structure map `SSet.SymmetricSpectrum.iterStructureMap` (HSS 1.2.2).
Catalogue: ht-def-symmetric-spectrum-with-values-in-a-simplicial-category-topo. -/
theorem iterStructureMap_app_eq_sSet (E : SymmetricSpectrumIn.{u} SSet.{u}) (n m : ℕ)
    (k : SimplexCategoryᵒᵖ) (x : (E.X n).obj k) (v : (SSet.intervalCube.{u} m).obj k) :
    (iterStructureMap E.σ n m).app k ⟨x, v⟩ =
      SSet.SymmetricSpectrum.iterStructureMap E.σ n k m x v := by
  induction m with
  | zero => rfl
  | succ m ih => exact congrArg (fun y => (E.σ (n + m)).app k ⟨y, v (Fin.last m)⟩) (ih _)

/-- `σᵐ` of a family in `SSet` on a simplex, as the elementwise iterated map.
Catalogue: ht-def-symmetric-spectrum-with-values-in-a-simplicial-category-topo. -/
theorem iterStructureMap_app {X : ℕ → SSet.{u}} (σ : ∀ n, X n ⊙ᵣ (Δ[1] : SSet.{u}) ⟶ X (n + 1))
    (n m : ℕ) (k : SimplexCategoryᵒᵖ) (x : (X n).obj k) (v : (SSet.intervalCube.{u} m).obj k) :
    (iterStructureMap σ n m).app k ⟨x, v⟩ =
      SSet.SymmetricSpectrum.iterStructureMap σ n k m x v := by
  induction m with
  | zero => rfl
  | succ m ih => exact congrArg (fun y => (σ (n + m)).app k ⟨y, v (Fin.last m)⟩) (ih _)

/-- A symmetric spectrum of simplicial sets as a spectrum in `SSet` acting on itself.
Catalogue: ht-def-symmetric-spectrum-with-values-in-a-simplicial-category-topo. -/
noncomputable def ofSSet (E : SSet.SymmetricSpectrum.{u}) : SymmetricSpectrumIn.{u} SSet.{u} where
  X := E.X
  base n := toUnit _ ≫ E.base n
  act := E.act
  act_base n γ := by rw [Category.assoc, E.act_base]
  σ := E.σ
  σ_base n := by
    change ((toUnit _ ≫ E.base n) ▷ Δ[1]) ≫ E.σ n = _
    rw [comp_whiskerRight, Category.assoc, E.σ_base, ← Category.assoc, ← Category.assoc,
      toUnit_unique (_ ≫ toUnit _) (terminal.from _ ≫ toUnit _)]
    rfl
  σ_boundary n := by
    change (E.X n ◁ (SSet.boundary.{u} 1).ι) ≫ E.σ n = _
    rw [E.σ_boundary, ← Category.assoc, toUnit_unique (toUnit _) (terminal.from _ ≫ toUnit _)]
    rfl
  equivariant n m γ τ := NatTrans.ext (funext fun k =>
    ConcreteCategory.hom_ext _ _ fun ⟨x, v⟩ =>
      (iterStructureMap_app E.σ n m k _ _).trans ((E.equivariant n m γ τ k x v).trans
        (congrArg _ (iterStructureMap_app E.σ n m k x v).symm)))

/-- Inhabitant of `SymmetricSpectrumIn`: the integral Eilenberg–MacLane spectrum `Hℤ = ℤ[S]`,
levels `ℤ̃[Sⁿ]` (HSS Example 1.2.5), in `C = SSet` acting on itself.
Catalogue: ht-def-symmetric-spectrum-with-values-in-a-simplicial-category-topo. -/
noncomputable def eilenbergMacLaneInt : SymmetricSpectrumIn.{0} SSet.{0} :=
  ofSSet (SSet.SymmetricSpectrum.eilenbergMacLane.{0} ℤ)

/-- The change of coefficients `A[L] → B[L]` of simplicial sets along `φ : A →+ B`.
Catalogue: ht-def-symmetric-spectrum-with-values-in-a-simplicial-category-topo. -/
noncomputable def coeffMap {A B : Type u} [AddCommGroup A] [AddCommGroup B] (φ : A →+ B)
    (L : SSet.{u}) (ℓ : 𝟙_ SSet.{u} ⟶ L) :
    SSet.reducedLinearization A L ℓ ⟶ SSet.reducedLinearization B L ℓ where
  app k := TypeCat.ofHom (ReducedLinearization.mapCoeff φ (ℓ.app k PUnit.unit))
  naturality k k' θ := ConcreteCategory.hom_ext _ _ fun y => by
    obtain ⟨F, rfl⟩ := QuotientAddGroup.mk_surjective y
    exact congrArg QuotientAddGroup.mk
      (Finsupp.mapDomain_mapRange (fun x => L.map θ x) F φ φ.map_zero φ.map_add).symm

open SSet.SymmetricSpectrum in
/-- The map `A[X] → B[X]` of a coefficient homomorphism `φ : A →+ B`.
Catalogue: ht-def-symmetric-spectrum-with-values-in-a-simplicial-category-topo. -/
noncomputable def linearizationMap {A B : Type u} [AddCommGroup A] [AddCommGroup B]
    (φ : A →+ B) (X : SSet.SymmetricSpectrum.{u}) :
    Hom (ofSSet (linearization A X)) (ofSSet (linearization B X)) where
  app n := coeffMap φ (X.X n) (X.base n)
  base n := NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun _ =>
    map_zero (ReducedLinearization.mapCoeff φ ((X.base n).app k PUnit.unit)))
  act n γ := NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun y => by
    obtain ⟨F, rfl⟩ := QuotientAddGroup.mk_surjective y
    exact congrArg QuotientAddGroup.mk (Finsupp.mapDomain_mapRange
      (fun x => (X.act n γ).hom.app k x) F φ φ.map_zero φ.map_add).symm)
  σ n := NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun ⟨y, t⟩ => by
    obtain ⟨F, rfl⟩ := QuotientAddGroup.mk_surjective y
    exact congrArg QuotientAddGroup.mk (Finsupp.mapDomain_mapRange
      (fun x => (X.σ n).app k ⟨x, t⟩) F φ φ.map_zero φ.map_add).symm)

/-- Inhabitant of `Hom`: reduction mod `2`, `Hℤ → H𝔽₂`, induced by `ℤ → ℤ/2` on `ℤ[S] → 𝔽₂[S]`
(HSS Example 1.2.5), with `C = SSet` acting on itself.
Catalogue: ht-def-symmetric-spectrum-with-values-in-a-simplicial-category-topo. -/
noncomputable def reductionModTwo :
    Hom (ofSSet (SSet.SymmetricSpectrum.eilenbergMacLane.{0} ℤ))
      (ofSSet (SSet.SymmetricSpectrum.eilenbergMacLane.{0} (ZMod 2))) :=
  linearizationMap (Int.castAddHom (ZMod 2)) SSet.SymmetricSpectrum.sphereSpectrum.{0}

/-- On a generator the reduction is `a · x ↦ (a mod 2) · x`: it reduces coefficients mod `2`.
Catalogue: ht-def-symmetric-spectrum-with-values-in-a-simplicial-category-topo. -/
theorem reductionModTwo_of (n : ℕ) (k : SimplexCategoryᵒᵖ) (a : ℤ)
    (x : (SSet.SymmetricSpectrum.sphereSpectrum.{0}.X n).obj k) :
    (reductionModTwo.app n).app k (ReducedLinearization.of ℤ _
      ((SSet.SymmetricSpectrum.sphereSpectrum.{0}.base n).app k PUnit.unit) a x) =
      ReducedLinearization.of (ZMod 2) _
        ((SSet.SymmetricSpectrum.sphereSpectrum.{0}.base n).app k PUnit.unit) (a : ZMod 2) x :=
  congrArg QuotientAddGroup.mk (Finsupp.mapRange_single (f := Int.castAddHom (ZMod 2))
    (hf := map_zero _))

end CategoryTheory.SymmetricSpectrumIn

namespace PointedSSet

/-- On a generator the assembly map is `(a·x) ∧ l ↦ a·(x ∧ l)`.
Catalogue: ht-con-assembly-map-for-simplicial-a-linearization. -/
theorem assembly_of (A : Type u) [AddCommGroup A] (K L : PointedSSet.{u}) (k : SimplexCategoryᵒᵖ)
    (a : A) (x : K.right.obj k) (l : L.right.obj k) :
    (assembly A K L).app k ⟨ReducedLinearization.of A _ (K.hom.app k PUnit.unit) a x, l⟩ =
      ReducedLinearization.of A ((smashQuot K L).right.obj k)
        ((smashQuot K L).hom.app k PUnit.unit) a
        (Quot.mk _ (x, l)) :=
  congrArg QuotientAddGroup.mk Finsupp.mapDomain_single

/-- The assembly map kills `A[K] ∨ L`: `y ∧ ∗ ↦ 0`, so it is defined on `A[K] ∧ L`.
Catalogue: ht-con-assembly-map-for-simplicial-a-linearization. -/
theorem assembly_base (A : Type u) [AddCommGroup A] (K L : PointedSSet.{u})
    (k : SimplexCategoryᵒᵖ) (y : ((reducedLinearization A).obj K).obj k) :
    (assembly A K L).app k ⟨y, L.hom.app k PUnit.unit⟩ =
      (0 : ReducedLinearization A ((smashQuot K L).right.obj k)
        ((smashQuot K L).hom.app k PUnit.unit)) := by
  obtain ⟨F, rfl⟩ := QuotientAddGroup.mk_surjective y
  show (QuotientAddGroup.mk (Finsupp.mapDomain (fun x =>
    (Quot.mk _ (x, L.hom.app k PUnit.unit) : (smashQuot K L).right.obj k)) F) :
      ReducedLinearization A _ ((smashQuot K L).hom.app k PUnit.unit)) = 0
  refine (QuotientAddGroup.eq_zero_iff _).2 ?_
  exact F.induction_linear ((congrArg (· ∈ _) Finsupp.mapDomain_zero).mpr (zero_mem _))
    (fun F G hF hG => (congrArg (· ∈ _) Finsupp.mapDomain_add).mpr (add_mem hF hG))
    fun x a => by
      have hx : (Quot.mk _ (x, L.hom.app k PUnit.unit) : (smashQuot K L).right.obj k) =
          (smashQuot K L).hom.app k PUnit.unit := Quot.sound (Or.inr ⟨Or.inr rfl, Or.inl rfl⟩)
      exact ⟨a, (Finsupp.singleAddHom_apply _ _).trans
        ((Finsupp.mapDomain_single (f := fun x =>
          (Quot.mk _ (x, L.hom.app k PUnit.unit) : (smashQuot K L).right.obj k))).trans
            (congrArg (Finsupp.single · a) hx)).symm⟩

/-- The quotient map `K × L → smashQuot K L`.
Catalogue: ht-con-assembly-map-for-simplicial-a-linearization. -/
def smashQuotπ (K L : PointedSSet.{u}) : K.right ⊗ L.right ⟶ (smashQuot K L).right where
  app _ := TypeCat.ofHom fun p => Quot.mk _ p
  naturality _ _ _ := rfl

/-- The wedge `K ∨ L` goes to the base point of `smashQuot K L`.
Catalogue: ht-con-assembly-map-for-simplicial-a-linearization. -/
theorem wedgeInclusion_smashQuotπ (K L : PointedSSet.{u}) :
    wedgeInclusion K L ≫ smashQuotπ K L = toUnit _ ≫ (smashQuot K L).hom := by
  apply coprod.hom_ext
  · rw [wedgeInclusion, coprod.inl_desc_assoc]
    ext k x; exact Quot.sound (Or.inr ⟨Or.inr rfl, Or.inl rfl⟩)
  · rw [wedgeInclusion, coprod.inr_desc_assoc]
    ext k x; exact Quot.sound (Or.inr ⟨Or.inl rfl, Or.inl rfl⟩)

/-- A pair in the wedge `Kₖ ∨ Lₖ` goes under `pushout.inl` to the base point of `K ∧ L`.
Catalogue: ht-con-assembly-map-for-simplicial-a-linearization. -/
theorem smash_inl_app_of_mem (K L : PointedSSet.{u}) (k : SimplexCategoryᵒᵖ)
    (p : K.right.obj k × L.right.obj k)
    (hp : p.1 = K.hom.app k PUnit.unit ∨ p.2 = L.hom.app k PUnit.unit) :
    (pushout.inl (wedgeInclusion K L) (toUnit _)).app k p =
      (pushout.inr (wedgeInclusion K L) (toUnit _)).app k PUnit.unit := by
  have hl := coprod.inl ≫= pushout.condition (f := wedgeInclusion K L) (g := toUnit _)
  have hr := coprod.inr ≫= pushout.condition (f := wedgeInclusion K L) (g := toUnit _)
  rw [wedgeInclusion, coprod.inl_desc_assoc, comp_toUnit_assoc] at hl
  rw [wedgeInclusion, coprod.inr_desc_assoc, comp_toUnit_assoc] at hr
  obtain ⟨a, b⟩ := p
  rcases hp with (e : a = _) | (e : b = _)
  · subst e; exact ConcreteCategory.congr_hom (NatTrans.congr_app hr k) b
  · subst e; exact ConcreteCategory.congr_hom (NatTrans.congr_app hl k) a

/-- The comparison `smashQuot K L → K ∧ L`, the class of `(x, l)` to `pushout.inl (x, l)`.
Catalogue: ht-con-assembly-map-for-simplicial-a-linearization. -/
noncomputable def smashQuotToSmash (K L : PointedSSet.{u}) :
    (smashQuot K L).right ⟶ pushout (wedgeInclusion K L) (toUnit _) where
  app k := TypeCat.ofHom (Quot.lift (fun p => (pushout.inl (wedgeInclusion K L) (toUnit _)).app k p)
    fun a b h => h.elim (congrArg _) fun ⟨ha, hb⟩ =>
      (smash_inl_app_of_mem K L k a ha).trans (smash_inl_app_of_mem K L k b hb).symm)
  naturality _ _ θ := by
    ext x; obtain ⟨p⟩ := x
    exact NatTrans.naturality_apply (pushout.inl (wedgeInclusion K L) (toUnit _)) θ p

/-- The comparison is based.
Catalogue: ht-con-assembly-map-for-simplicial-a-linearization. -/
theorem smashQuot_hom_smashQuotToSmash (K L : PointedSSet.{u}) :
    (smashQuot K L).hom ≫ smashQuotToSmash K L = pushout.inr (wedgeInclusion K L) (toUnit _) := by
  ext k ⟨⟩; exact smash_inl_app_of_mem K L k _ (Or.inl rfl)

/-- The underlying simplicial sets of `smashQuot K L` and of `K ∧ L` agree.
Catalogue: ht-con-assembly-map-for-simplicial-a-linearization. -/
noncomputable def smashQuotRightIso (K L : PointedSSet.{u}) :
    (smashQuot K L).right ≅ pushout (wedgeInclusion K L) (toUnit _) where
  hom := smashQuotToSmash K L
  inv := pushout.desc (smashQuotπ K L) (smashQuot K L).hom (wedgeInclusion_smashQuotπ K L)
  hom_inv_id := by
    ext k x; obtain ⟨p⟩ := x
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (pushout.inl_desc (smashQuotπ K L)
      (smashQuot K L).hom (wedgeInclusion_smashQuotπ K L)) k) p
  inv_hom_id := by
    apply pushout.hom_ext
    · rw [pushout.inl_desc_assoc, Category.comp_id]; rfl
    · rw [pushout.inr_desc_assoc, Category.comp_id]
      exact smashQuot_hom_smashQuotToSmash K L

/-- `smashQuot K L` is the catalogued smash product `K ∧ L` (`PointedSSet.smash`,
ht-def-smash-product-2) under `K` and `L`.
Catalogue: ht-con-assembly-map-for-simplicial-a-linearization. -/
noncomputable def smashQuotIso (K L : PointedSSet.{u}) : smashQuot K L ≅ smash.obj (K, L) :=
  Under.isoMk (smashQuotRightIso K L) (smashQuot_hom_smashQuotToSmash K L)

/-- The agreement sends the class of `(x, l)` to the image of `(x, l)` under `pushout.inl`.
Catalogue: ht-con-assembly-map-for-simplicial-a-linearization. -/
theorem smashQuotIso_hom_mk (K L : PointedSSet.{u}) (k : SimplexCategoryᵒᵖ) (x : K.right.obj k)
    (l : L.right.obj k) :
    (smashQuotIso K L).hom.right.app k (Quot.mk _ (x, l)) =
      (pushout.inl (wedgeInclusion K L) (toUnit _)).app k (x, l) := rfl

/-- The identity has degree `1`.
Catalogue: ht-def-degree-of-a-map. -/
theorem degree_id {K : PointedSSet.{u}} (h : ReducedHomologyRankOne K) : degree h (𝟙 K) = 1 := by
  have e : reducedChainMap (𝟙 K) = 𝟙 _ := coequalizer.hom_ext
    (show cokernel.π _ ≫ _ = cokernel.π _ ≫ _ by
      simp only [reducedChainMap, cokernel.map, Under.id_right, CategoryTheory.Functor.map_id,
        coequalizer_as_cokernel, Category.id_comp, IsColimit.desc_self, Cofork.ofπ_pt]; rfl)
  simp only [degree, e, HomologicalComplex.homologyMap_id, AddCommGrpCat.hom_id,
    AddMonoidHom.id_apply, AddEquiv.apply_symm_apply]

/-- A self-map through the basepoint (the constant map) has degree `0`.
Catalogue: ht-def-degree-of-a-map. -/
theorem degree_eq_zero_of_const {K : PointedSSet.{u}} (h : ReducedHomologyRankOne K) (f : K ⟶ K)
    (hf : f.right = toUnit K.right ≫ K.hom) : degree h f = 0 := by
  have e : reducedChainMap f = 0 := coequalizer.hom_ext
    (show cokernel.π _ ≫ _ = cokernel.π _ ≫ _ by
      simp only [reducedChainMap, cokernel.map, hf, Functor.map_comp, coequalizer_as_cokernel,
        Category.assoc, cokernel.condition, comp_zero, cokernel.desc_zero]; rfl)
  simp only [degree, e, HomologicalComplex.homologyMap_zero, AddCommGrpCat.hom_zero,
    AddMonoidHom.zero_apply, map_zero]

namespace SphereZeroPrep

/-- The constant simplicial set on two points.
Catalogue: ht-def-degree-of-a-map. -/
abbrev twoPoints : SSet.{0} := (Functor.const SimplexCategoryᵒᵖ).obj (Fin 2)

/-- The vertex `b` of `twoPoints`.
Catalogue: ht-def-degree-of-a-map. -/
def vertex (b : Fin 2) : 𝟙_ SSet.{0} ⟶ twoPoints where
  app _ := TypeCat.ofHom fun _ => b
  naturality _ _ _ := rfl

/-- The `0`-sphere `S⁰ = {0, 1}`, based at `0`.
Catalogue: ht-def-degree-of-a-map. -/
def sphereZero : PointedSSet.{0} := Under.mk (vertex 0)

/-- The coefficients `ℤ`.
Catalogue: ht-def-degree-of-a-map. -/
abbrev coeff : AddCommGrpCat.{0} := AddCommGrpCat.of (ULift.{0} ℤ)

/-- The summand of a chain of `twoPoints` at `b`, pushed to the point.
Catalogue: ht-def-degree-of-a-map. -/
noncomputable def projSummand (n : ℕ) :
    Fin 2 → (coeff ⟶ (𝟙_ SSet.{0}).chainComplex coeff |>.X n) :=
  ![0, (𝟙_ SSet.{0}).ιChainComplex (n := n) PUnit.unit]

/-- The `n`-th component of `C(S⁰) → C(∗)`.
Catalogue: ht-def-degree-of-a-map. -/
noncomputable def projF (n : ℕ) :
    (twoPoints.chainComplex coeff).X n ⟶ ((𝟙_ SSet.{0}).chainComplex coeff).X n :=
  Sigma.desc fun x : twoPoints _⦋n⦌ => projSummand n x

/-- `projF` on the summand of a simplex.
Catalogue: ht-def-degree-of-a-map. -/
@[reassoc]
theorem ι_projF (n : ℕ) (x : twoPoints _⦋n⦌) :
    twoPoints.ιChainComplex x ≫ projF n = projSummand n x :=
  Sigma.ι_desc _ _

/-- Every point of `Fin 2` is `0` or `1`.
Catalogue: ht-def-degree-of-a-map. -/
theorem fin_two_cases : ∀ b : Fin 2, b = 0 ∨ b = 1 :=
  Fin.forall_fin_two.2 ⟨Or.inl rfl, Or.inr rfl⟩

/-- `C(S⁰) → C(∗)`, killing the base vertex and sending the other to the point.
Catalogue: ht-def-degree-of-a-map. -/
noncomputable def proj : twoPoints.chainComplex coeff ⟶ (𝟙_ SSet.{0}).chainComplex coeff where
  f := projF
  comm' := by
    rintro _ n rfl
    refine SSet.chainComplex_hom_ext fun x => ?_
    have hδ (i : Fin (n + 2)) : twoPoints.δ i x = x := rfl
    simp only [SSet.ιChainComplex_d_assoc, Preadditive.sum_comp, Linear.smul_comp, hδ, ι_projF,
      ι_projF_assoc]
    rcases fin_two_cases x with h | h <;> rw [h]
    · simp [projSummand]
    · simp [projSummand]; rfl

/-- `C(S⁰) → C(∗)` kills the chains of the base vertex.
Catalogue: ht-def-degree-of-a-map. -/
theorem vertex_zero_proj : SSet.chainComplexMap (vertex 0) coeff ≫ proj = 0 := by
  refine HomologicalComplex.hom_ext _ _ fun n => SSet.chainComplex_hom_ext fun x => ?_
  simp only [HomologicalComplex.comp_f, SSet.ι_chainComplexMap_f_assoc, HomologicalComplex.zero_f,
    Limits.comp_zero]
  exact ι_projF n _

/-- `C(S⁰) → C(∗)` is a retraction of the chains of the other vertex.
Catalogue: ht-def-degree-of-a-map. -/
theorem vertex_one_proj : SSet.chainComplexMap (vertex 1) coeff ≫ proj = 𝟙 _ := by
  refine HomologicalComplex.hom_ext _ _ fun n => SSet.chainComplex_hom_ext fun x => ?_
  simp only [HomologicalComplex.comp_f, SSet.ι_chainComplexMap_f_assoc, HomologicalComplex.id_f,
    Category.comp_id]
  exact ι_projF n _

/-- `C(S⁰)/C(∗) ≅ C(∗)`, through the non-base vertex.
Catalogue: ht-def-degree-of-a-map. -/
noncomputable def cokernelIso :
    cokernel (SSet.chainComplexMap (vertex 0) coeff) ≅ (𝟙_ SSet.{0}).chainComplex coeff where
  hom := cokernel.desc _ proj vertex_zero_proj
  inv := SSet.chainComplexMap (vertex 1) coeff ≫ cokernel.π _
  hom_inv_id := by
    refine coequalizer.hom_ext ?_
    rw [coequalizer_as_cokernel, cokernel.π_desc_assoc, Category.comp_id]
    refine HomologicalComplex.hom_ext _ _ fun n => SSet.chainComplex_hom_ext fun x => ?_
    have hc := congrArg (fun φ => (𝟙_ SSet.{0}).ιChainComplex (n := n) PUnit.unit ≫ φ.f n)
      (cokernel.condition (SSet.chainComplexMap (vertex 0) coeff))
    simp only [HomologicalComplex.comp_f, SSet.ι_chainComplexMap_f_assoc,
      HomologicalComplex.zero_f, Limits.comp_zero] at hc
    simp only [proj, HomologicalComplex.comp_f, ι_projF_assoc]
    rcases fin_two_cases x with h | h <;> rw [h]
    · simp only [projSummand, Matrix.cons_val_zero, zero_comp]
      exact hc.symm
    · simp only [projSummand, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        SSet.ι_chainComplexMap_f_assoc]
      rfl
  inv_hom_id := by
    rw [Category.assoc, cokernel.π_desc, vertex_one_proj]

/-- The reduced chains of `S⁰` are the chains of a point, `C̃(S⁰) ≅ C(∗)`.
Catalogue: ht-def-degree-of-a-map. -/
noncomputable def reducedIso :
    reducedChainComplex sphereZero ≅ (𝟙_ SSet.{0}).chainComplex coeff :=
  cokernelIso

/-- The point is connected.
Catalogue: ht-def-degree-of-a-map. -/
instance isConnected_unit : (𝟙_ SSet.{0}).IsConnected :=
  (SSet.isConnected_iff_nonempty_unique _).2 ⟨{
    default := SSet.π₀.mk PUnit.unit
    uniq := fun x => by
      obtain ⟨⟨⟩, rfl⟩ := SSet.π₀.mk_surjective x
      rfl }⟩

/-- The point has no non-degenerate simplices above dimension `0`.
Catalogue: ht-def-degree-of-a-map. -/
instance hasDimensionLT_unit : (𝟙_ SSet.{0}).HasDimensionLT 1 where
  degenerate_eq_top n hn := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    exact Set.eq_univ_of_forall fun x => (𝟙_ SSet.{0}).σ_mem_degenerate 0 PUnit.unit

/-- `H₀(∗; ℤ) ≅ ℤ`.
Catalogue: ht-def-degree-of-a-map. -/
noncomputable def homologyZeroIso : (𝟙_ SSet.{0}).homology coeff 0 ≅ coeff :=
  asIso ((𝟙_ SSet.{0}).homology₀ε coeff)

/-- `Hₙ(∗; ℤ) = 0` for `n ≥ 1`.
Catalogue: ht-def-degree-of-a-map. -/
theorem isZero_homology (n : ℕ) (hn : n ≠ 0) : IsZero ((𝟙_ SSet.{0}).homology coeff n) := by
  have hz : IsZero ((((𝟙_ SSet.{0}).normalizedChainComplex coeff)).homology n) :=
    (HomologicalComplex.exactAt_iff_isZero_homology _ _).1
      (ShortComplex.exact_of_isZero_X₂ _
        ((𝟙_ SSet.{0}).isZero_normalizedChainComplex_X_of_hasDimensionLT coeff n 1))
  exact hz.of_iso (asIso (HomologicalComplex.homologyMap
    ((𝟙_ SSet.{0}).toNormalizedChainComplex coeff) n))

end SphereZeroPrep

/-- Inhabitant of `ReducedHomologyRankOne`: the `0`-sphere `S⁰` has reduced integral homology `ℤ`
in dimension `0` and `0` elsewhere (`H̃(S⁰) = H(∗)`), the sphere on which the degree of
Exercise E.II.2 is defined.
Catalogue: ht-def-degree-of-a-map. -/
noncomputable def sphereZero_prepWitness : ReducedHomologyRankOne SphereZeroPrep.sphereZero where
  dim := 0
  gen := (((HomologicalComplex.homologyFunctor _ _ 0).mapIso SphereZeroPrep.reducedIso ≪≫
    SphereZeroPrep.homologyZeroIso).addCommGroupIsoToAddEquiv).trans AddEquiv.ulift
  vanish n hn := AddCommGrpCat.subsingleton_of_isZero
    ((SphereZeroPrep.isZero_homology n hn).of_iso
      ((HomologicalComplex.homologyFunctor _ _ n).mapIso SphereZeroPrep.reducedIso))

end PointedSSet

namespace SSet.SymmetricSpectrum

/-- The Eilenberg–MacLane spectrum `HA` is the linearization `A[S]` of the sphere spectrum.
Catalogue: ht-def-a-linearization-of-a-symmetric-spectrum-of-simplicial-sets. -/
theorem eilenbergMacLane_eq_linearization (A : Type u) [AddCommGroup A] :
    eilenbergMacLane A = linearization A sphereSpectrum.{u} := rfl

/-- Over the trivial group every level of `A[X]` is a point.
Catalogue: ht-def-a-linearization-of-a-symmetric-spectrum-of-simplicial-sets. -/
theorem subsingleton_linearization_punit (X : SSet.SymmetricSpectrum.{u}) (n : ℕ)
    (k : SimplexCategoryᵒᵖ) : Subsingleton (((linearization PUnit.{u + 1} X).X n).obj k) :=
  ⟨fun y z => by
    obtain ⟨F, rfl⟩ := QuotientAddGroup.mk_surjective y
    obtain ⟨G, rfl⟩ := QuotientAddGroup.mk_surjective z
    exact congrArg _ (Finsupp.ext fun _ => Subsingleton.elim _ _)⟩

/-- `A[X]` sends the generator `a·x ∧ t` to the generator `a·σ(x ∧ t)`, for every `A` and `a`.
Catalogue: ht-def-a-linearization-of-a-symmetric-spectrum-of-simplicial-sets. -/
theorem linearization_σ_of (A : Type u) [AddCommGroup A] (X : SSet.SymmetricSpectrum.{u}) (n : ℕ)
    (k : SimplexCategoryᵒᵖ) (a : A) (x : (X.X n).obj k) (t : (Δ[1] : SSet.{u}).obj k) :
    ((linearization A X).σ n).app k
        ⟨ReducedLinearization.of A _ ((X.base n).app k PUnit.unit) a x, t⟩ =
      ReducedLinearization.of A _ ((X.base (n + 1)).app k PUnit.unit) a ((X.σ n).app k ⟨x, t⟩) :=
  congrArg QuotientAddGroup.mk Finsupp.mapDomain_single

/-- `ℤ[X]` sends the generator `x ∧ t` to the generator `σ(x ∧ t)`.
Catalogue: ht-def-a-linearization-of-a-symmetric-spectrum-of-simplicial-sets. -/
theorem linearizationAb_σ_of (X : SSet.SymmetricSpectrum.{0}) (n : ℕ) (k : SimplexCategoryᵒᵖ)
    (x : (X.X n).obj k) (t : (Δ[1] : SSet.{0}).obj k) :
    ((linearizationAb X).σ n).app k
        ⟨ReducedLinearization.of ℤ _ ((X.base n).app k PUnit.unit) 1 x, t⟩ =
      ReducedLinearization.of ℤ _ ((X.base (n + 1)).app k PUnit.unit) 1 ((X.σ n).app k ⟨x, t⟩) :=
  congrArg QuotientAddGroup.mk Finsupp.mapDomain_single

/-- Agreement with Schwede, Definition 6.24: in level `n`, `A[X]ₙ` is the dimensionwise reduced
`A`-linearization `A[Xₙ]` of `Xₙ`; `γ ∈ Σₙ` acts on a generator `a·x` by `a·(γx)` (the action
induced from `Xₙ`); and the structure map sends `a·x ∧ t` to `a·σₙ(x ∧ t)`, i.e. it is the assembly
`(Σ aᵢxᵢ) ∧ t ↦ Σ aᵢ(xᵢ ∧ t)` followed by `A[σₙ]`.
Catalogue: ht-def-a-linearization-of-a-symmetric-spectrum-of-simplicial-sets. -/
theorem linearization_agreement (A : Type u) [AddCommGroup A] (X : SSet.SymmetricSpectrum.{u})
    (n : ℕ) :
    (linearization A X).X n = SSet.reducedLinearization A (X.X n) (X.base n) ∧
    (∀ (γ : Equiv.Perm (Fin n)) (k : SimplexCategoryᵒᵖ) (a : A) (x : (X.X n).obj k),
      ((linearization A X).act n γ).hom.app k
          (ReducedLinearization.of A _ ((X.base n).app k PUnit.unit) a x) =
        ReducedLinearization.of A _ ((X.base n).app k PUnit.unit) a ((X.act n γ).hom.app k x)) ∧
    ∀ (k : SimplexCategoryᵒᵖ) (a : A) (x : (X.X n).obj k) (t : (Δ[1] : SSet.{u}).obj k),
      ((linearization A X).σ n).app k
          ⟨ReducedLinearization.of A _ ((X.base n).app k PUnit.unit) a x, t⟩ =
        ReducedLinearization.of A _ ((X.base (n + 1)).app k PUnit.unit) a
          ((X.σ n).app k ⟨x, t⟩) :=
  ⟨rfl, fun _ _ _ _ => congrArg QuotientAddGroup.mk Finsupp.mapDomain_single,
    linearization_σ_of A X n⟩

/-- The trivial symmetric spectrum, a point in every level.
Catalogue: ht-con-the-chain-complex-cx-of-a-symmetric-spectrum-of-simplicial-s. -/
noncomputable def trivialSpectrum : SSet.SymmetricSpectrum.{0} where
  X _ := 𝟙_ SSet.{0}
  base _ := 𝟙 _
  act _ := 1
  act_base _ _ := toUnit_unique _ _
  σ _ := toUnit _
  σ_base _ := toUnit_unique _ _
  σ_boundary _ := toUnit_unique _ _
  equivariant _ _ _ _ _ _ _ := rfl

/-- `ℤ[∗] = 0`: every level of the linearization of the trivial spectrum is a point.
Catalogue: ht-con-the-chain-complex-cx-of-a-symmetric-spectrum-of-simplicial-s. -/
instance subsingleton_linearizationAb_trivial (n : ℕ) (k : SimplexCategoryᵒᵖ) :
    Subsingleton (((linearizationAb trivialSpectrum).X n).obj k) :=
  ⟨fun y z => by
    obtain ⟨F, rfl⟩ := QuotientAddGroup.mk_surjective y
    obtain ⟨G, rfl⟩ := QuotientAddGroup.mk_surjective z
    have hs (x : ((trivialSpectrum.X n).obj k)) : x = (trivialSpectrum.base n).app k PUnit.unit := rfl
    refine (QuotientAddGroup.eq).2 ⟨(-F + G) ((trivialSpectrum.base n).app k PUnit.unit), ?_⟩
    refine Finsupp.ext fun x => ?_
    rw [hs x, Finsupp.singleAddHom_apply, Finsupp.single_eq_same]⟩

end SSet.SymmetricSpectrum

namespace SSet.SymmetricSpectrumAb

/-- Inhabitant of `SymmetricSpectrumAb`: the integral Eilenberg–MacLane spectrum `Hℤ = ℤ[S]`,
levels the simplicial abelian groups `ℤ̃[Sⁿ]`.
Catalogue: ht-con-the-chain-complex-ca-of-a-symmetric-spectrum-of-abelian-grou. -/
noncomputable def eilenbergMacLaneInt : SymmetricSpectrumAb :=
  SymmetricSpectrum.linearizationAb SymmetricSpectrum.sphereSpectrum.{0}

/-- In simplicial degree `0` the shuffle is `x ↦ σ(s₀x, t₀)`.
Catalogue: ht-con-the-chain-complex-ca-of-a-symmetric-spectrum-of-abelian-grou. -/
theorem shuffle_zero (A : SymmetricSpectrumAb) (n : ℕ) (x : (A.X n).obj (op ⦋0⦌)) :
    A.shuffle n 0 x = (A.σ n).app (op ⦋0 + 1⦌)
        ⟨(A.X n).map (SimplexCategory.σ (n := 0) 0).op x, shuffleSimplex (k := 0) 0⟩ := by
  simp only [Nat.reduceAdd, shuffle, Finset.univ_unique, Fin.default_eq_zero, Fin.isValue,
    Int.reduceNeg, Fin.val_eq_zero, pow_zero, Monoidal.tensorObj_obj, one_smul,
    Finset.sum_singleton, AddMonoidHom.coe_comp, AddMonoidHom.mk'_apply, Function.comp_apply]

/-- In simplicial degree `1` the shuffle is `x ↦ σ(s₀x, t₀) − σ(s₁x, t₁)` (signs of `∇(ι ⊗ x)`).
Catalogue: ht-con-the-chain-complex-ca-of-a-symmetric-spectrum-of-abelian-grou. -/
theorem shuffle_one (A : SymmetricSpectrumAb) (n : ℕ) (x : (A.X n).obj (op ⦋1⦌)) :
    A.shuffle n 1 x = (A.σ n).app (op ⦋1 + 1⦌)
        ⟨(A.X n).map (SimplexCategory.σ (n := 1) 0).op x, shuffleSimplex (k := 1) 0⟩ -
      (A.σ n).app (op ⦋1 + 1⦌)
        ⟨(A.X n).map (SimplexCategory.σ (n := 1) 1).op x, shuffleSimplex (k := 1) 1⟩ := by
  simp only [Nat.reduceAdd, shuffle, Int.reduceNeg, Monoidal.tensorObj_obj, Fin.sum_univ_two,
    Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.zero_mod, pow_zero, one_smul, Nat.mod_succ, pow_one,
    neg_smul, AddMonoidHom.add_apply, AddMonoidHom.coe_comp, AddMonoidHom.mk'_apply,
    Function.comp_apply, AddMonoidHom.neg_apply, sub_eq_add_neg]

/-- `(N Aₙ)[-n]` carries the differential of `N Aₙ` multiplied by `(-1)ⁿ`.
Catalogue: ht-con-the-chain-complex-ca-of-a-symmetric-spectrum-of-abelian-grou. -/
theorem shiftedNormalized_d (A : SymmetricSpectrumAb) (n : ℕ) (i j : ℤ) :
    (A.shiftedNormalized n).d i j = (-(n : ℤ)).negOnePow •
      (((normalizedMooreComplex _).obj (A.levelModule n)).extend
        ComplexShape.embeddingDownNat).d (i + -(n : ℤ)) (j + -(n : ℤ)) := rfl

/-- `γ ∈ Σₙ` acts on `(N Aₙ)[-n]` through the sign representation: if the transposition of `Σ₂`
acts trivially on `A₂`, it acts by `-1` on `(N A₂)[-2]` (a `map_perm` without `sgn(γ)` gives `+1`).
Catalogue: ht-con-the-chain-complex-ca-of-a-symmetric-spectrum-of-abelian-grou. -/
theorem ChainIFunctor.map_swap_of_levelAct_eq_id {A : SymmetricSpectrumAb} (F : A.ChainIFunctor)
    (h : A.levelAct 2 (Equiv.swap 0 1) = 𝟙 _) :
    @ChainIFunctor.map A F (show FinInjOmega.FinitePart from (2 : ℕ))
      (show FinInjOmega.FinitePart from (2 : ℕ))
      ⟨show Fin 2 ↪ Fin 2 from (Equiv.swap 0 1).toEmbedding⟩ = -𝟙 _ := by
  rw [F.map_perm, h, CategoryTheory.Functor.map_id, HomologicalComplex.extendMap_id,
    CategoryTheory.Functor.map_id, Equiv.Perm.sign_swap (by decide)]
  simp only [Units.val_neg, Units.val_one, neg_smul, one_smul]
  rfl

/-- A levelwise trivial `A` has `(N Aₙ)[-n] = 0`.
Catalogue: ht-con-the-chain-complex-ca-of-a-symmetric-spectrum-of-abelian-grou. -/
theorem isZero_shiftedNormalized (A : SymmetricSpectrumAb)
    (h : ∀ n k, Subsingleton ((A.X n).obj k)) (n : ℕ) : IsZero (A.shiftedNormalized n) := by
  have hX (k : ℕ) : IsZero (((normalizedMooreComplex _).obj (A.levelModule n)).X k) :=
    @IsZero.of_mono_eq_zero _ _ _ _ _ (NormalizedMooreComplex.objX (A.levelModule n) k).arrow
      (Subobject.arrow_mono _) ((@ModuleCat.isZero_of_subsingleton _ _
        (ModuleCat.of ℤ ((A.X n).obj (op ⦋k⦌))) (h n _)).eq_of_tgt _ _)
  have hN : IsZero ((normalizedMooreComplex _).obj (A.levelModule n)) :=
    (IsZero.iff_id_eq_zero _).2 (HomologicalComplex.hom_ext _ _ fun k => (hX k).eq_of_src _ _)
  exact (shiftFunctor _ (-(n : ℤ))).map_isZero
    ((ComplexShape.embeddingDownNat.extendFunctor _).map_isZero hN)

/-- A levelwise trivial `A` has the zero `I`-functor.
Catalogue: ht-con-the-chain-complex-ca-of-a-symmetric-spectrum-of-abelian-grou. -/
theorem nonempty_chainIFunctor_of_subsingleton (A : SymmetricSpectrumAb)
    (h : ∀ n k, Subsingleton ((A.X n).obj k)) : Nonempty A.ChainIFunctor :=
  ⟨{ map := fun _ => 0
     map_id := fun n => (A.isZero_shiftedNormalized h n).eq_of_src _ _
     map_comp := fun _ _ => (A.isZero_shiftedNormalized h _).eq_of_src _ _
     map_succ := fun n k i hi => by
       exact (IsZero.of_iso ((HomologicalComplex.eval _ _ i).map_isZero
         (A.isZero_shiftedNormalized h n)) (A.shiftedNormalizedXIso n k i hi).symm).eq_of_src _ _
     map_perm := fun n _ => (A.isZero_shiftedNormalized h n).eq_of_src _ _ }⟩

/-- The zero spectrum `ℤ[∗]` has its `I`-functor `n ↦ (N Aₙ)[-n]`, so `CA` is defined for it.
Catalogue: ht-con-the-chain-complex-ca-of-a-symmetric-spectrum-of-abelian-grou. -/
theorem nonempty_chainIFunctor_zero :
    Nonempty (SymmetricSpectrum.linearizationAb SymmetricSpectrum.trivialSpectrum).ChainIFunctor :=
  nonempty_chainIFunctor_of_subsingleton _ fun _ _ => inferInstance

/-- Degenerate witness: the zero `I`-functor of the zero spectrum `ℤ[∗]`.
Catalogue: ht-con-the-chain-complex-ca-of-a-symmetric-spectrum-of-abelian-grou. -/
noncomputable def chainIFunctorZero :
    (SymmetricSpectrum.linearizationAb SymmetricSpectrum.trivialSpectrum).ChainIFunctor :=
  have h : ∀ n k, Subsingleton
      (((SymmetricSpectrum.linearizationAb SymmetricSpectrum.trivialSpectrum).X n).obj k) :=
    fun _ _ => inferInstance
  { map := fun _ => 0
    map_id := fun n => (isZero_shiftedNormalized _ h n).eq_of_src _ _
    map_comp := fun _ _ => (isZero_shiftedNormalized _ h _).eq_of_src _ _
    map_succ := fun n k i hi =>
      (IsZero.of_iso ((HomologicalComplex.eval _ _ i).map_isZero (isZero_shiftedNormalized _ h n))
        (shiftedNormalizedXIso _ n k i hi).symm).eq_of_src _ _
    map_perm := fun n _ => (isZero_shiftedNormalized _ h n).eq_of_src _ _ }

namespace TruncPrep

/-- The levels `S⁰, S¹, ∗, ∗, …` of the `1`-truncated sphere spectrum.
Catalogue: ht-con-the-chain-complex-ca-of-a-symmetric-spectrum-of-abelian-grou. -/
noncomputable def truncLevel (n : ℕ) : SSet.{0} :=
  match n with
  | 0 => SSet.SymmetricSpectrum.sphereSpectrum.{0}.X 0
  | 1 => SSet.SymmetricSpectrum.sphereSpectrum.{0}.X 1
  | _ + 2 => 𝟙_ SSet.{0}

/-- The levels above `1` are points.
Catalogue: ht-con-the-chain-complex-ca-of-a-symmetric-spectrum-of-abelian-grou. -/
theorem subsingleton_truncLevel (n : ℕ) (hn : 2 ≤ n) (k : SimplexCategoryᵒᵖ) :
    Subsingleton ((truncLevel n).obj k) := by
  obtain ⟨p, rfl⟩ : ∃ p, n = p + 2 := ⟨n - 2, by omega⟩
  exact ⟨fun _ _ => rfl⟩

/-- The `1`-truncated sphere spectrum `τ_{≤1} S`, extended by points above level `1`.
Catalogue: ht-con-the-chain-complex-ca-of-a-symmetric-spectrum-of-abelian-grou. -/
noncomputable def truncSphere : SSet.SymmetricSpectrum.{0} where
  X := truncLevel
  base
    | 0 => SSet.SymmetricSpectrum.sphereSpectrum.{0}.base 0
    | 1 => SSet.SymmetricSpectrum.sphereSpectrum.{0}.base 1
    | _ + 2 => 𝟙 _
  act
    | 0 => SSet.SymmetricSpectrum.sphereSpectrum.{0}.act 0
    | 1 => SSet.SymmetricSpectrum.sphereSpectrum.{0}.act 1
    | _ + 2 => 1
  act_base
    | 0, γ => SSet.SymmetricSpectrum.sphereSpectrum.{0}.act_base 0 γ
    | 1, γ => SSet.SymmetricSpectrum.sphereSpectrum.{0}.act_base 1 γ
    | _ + 2, _ => toUnit_unique _ _
  σ
    | 0 => SSet.SymmetricSpectrum.sphereSpectrum.{0}.σ 0
    | _ + 1 => toUnit _
  σ_base
    | 0 => SSet.SymmetricSpectrum.sphereSpectrum.{0}.σ_base 0
    | _ + 1 => toUnit_unique _ _
  σ_boundary
    | 0 => SSet.SymmetricSpectrum.sphereSpectrum.{0}.σ_boundary 0
    | _ + 1 => toUnit_unique _ _
  equivariant n m γ τ k x v := by
    match n, m with
    | 0, 0 => exact SSet.SymmetricSpectrum.sphereSpectrum.{0}.equivariant 0 0 γ τ k x v
    | 0, 1 => exact SSet.SymmetricSpectrum.sphereSpectrum.{0}.equivariant 0 1 γ τ k x v
    | 1, 0 => exact SSet.SymmetricSpectrum.sphereSpectrum.{0}.equivariant 1 0 γ τ k x v
    | 0, m + 2 =>
      have := subsingleton_truncLevel (0 + (m + 2)) (by omega) k
      exact Subsingleton.elim _ _
    | 1, m + 1 =>
      have := subsingleton_truncLevel (1 + (m + 1)) (by omega) k
      exact Subsingleton.elim _ _
    | n + 2, m =>
      have := subsingleton_truncLevel (n + 2 + m) (by omega) k
      exact Subsingleton.elim _ _

/-- `ℤ̃[K] = 0` for a one-point `K`.
Catalogue: ht-con-the-chain-complex-ca-of-a-symmetric-spectrum-of-abelian-grou. -/
theorem subsingleton_reducedLinearization {K : Type} (k₀ : K) [Subsingleton K] :
    Subsingleton (ReducedLinearization ℤ K k₀) := by
  refine ⟨fun y z => ?_⟩
  obtain ⟨F, rfl⟩ := QuotientAddGroup.mk_surjective y
  obtain ⟨G, rfl⟩ := QuotientAddGroup.mk_surjective z
  refine (QuotientAddGroup.eq_iff_sub_mem).2 ⟨(F - G) k₀, ?_⟩
  ext x
  rw [Subsingleton.elim x k₀]
  simp

/-- `S¹ = Δ[1]/∂Δ[1]` has no vertex off the base point.
Catalogue: ht-con-the-chain-complex-ca-of-a-symmetric-spectrum-of-abelian-grou. -/
instance isEmpty_openCube_one : IsEmpty (SSet.OpenCube.{0} 1 (op ⦋0⦌)) :=
  ⟨fun v => v.2 0 ((SSet.boundary_obj_eq_univ 0 1).symm ▸ Set.mem_univ _)⟩

/-- The symmetric spectrum of abelian groups `ℤ[τ_{≤1} S]`: `ℤ̃[S⁰]`, `ℤ̃[S¹]`, then `0`.
Catalogue: ht-con-the-chain-complex-ca-of-a-symmetric-spectrum-of-abelian-grou. -/
noncomputable def truncHZ : SymmetricSpectrumAb :=
  SSet.SymmetricSpectrum.linearizationAb truncSphere

/-- The levels `Aₙ`, `n ≥ 2`, of `ℤ[τ_{≤1} S]` vanish.
Catalogue: ht-con-the-chain-complex-ca-of-a-symmetric-spectrum-of-abelian-grou. -/
theorem subsingleton_truncHZ (n : ℕ) (hn : 2 ≤ n) (k : SimplexCategoryᵒᵖ) :
    Subsingleton ((truncHZ.X n).obj k) :=
  have : Subsingleton ((truncSphere.X n).obj k) := subsingleton_truncLevel n hn k
  subsingleton_reducedLinearization _

/-- The vertices of `A₁ = ℤ̃[S¹]` vanish.
Catalogue: ht-con-the-chain-complex-ca-of-a-symmetric-spectrum-of-abelian-grou. -/
theorem subsingleton_truncHZ_one_zero : Subsingleton ((truncHZ.X 1).obj (op ⦋0⦌)) :=
  have : Subsingleton ((truncSphere.X 1).obj (op ⦋0⦌)) :=
    ⟨fun a b => match a, b with
      | none, none => rfl
      | some v, _ => isEmptyElim v
      | _, some v => isEmptyElim v⟩
  subsingleton_reducedLinearization _

/-- A vanishing level has vanishing normalized chains.
Catalogue: ht-con-the-chain-complex-ca-of-a-symmetric-spectrum-of-abelian-grou. -/
theorem isZero_normalized (n k : ℕ) (h : Subsingleton ((truncHZ.X n).obj (op ⦋k⦌))) :
    IsZero (((normalizedMooreComplex _).obj (truncHZ.levelModule n)).X k) :=
  @IsZero.of_mono_eq_zero _ _ _ _ _ (NormalizedMooreComplex.objX (truncHZ.levelModule n) k).arrow
    (Subobject.arrow_mono _) ((@ModuleCat.isZero_of_subsingleton _ _
      (ModuleCat.of ℤ ((truncHZ.X n).obj (op ⦋k⦌))) h).eq_of_tgt _ _)

/-- `S⁰` is a constant simplicial set, so `A₀ = ℤ̃[S⁰]` is constant.
Catalogue: ht-con-the-chain-complex-ca-of-a-symmetric-spectrum-of-abelian-grou. -/
theorem levelModule_zero_map {k : SimplexCategoryᵒᵖ} (θ : k ⟶ k) :
    (truncHZ.levelModule 0).map θ = 𝟙 _ := by
  have hθ : (fun z : (truncSphere.X 0).obj k => (truncSphere.X 0).map θ z) = id :=
    funext fun z => by
      cases z with
      | none => rfl
      | some v =>
        exact (dif_pos fun i => i.elim0 :
          SSet.OpenCube.normalize _ = some _).trans
            (congrArg some (Subtype.ext (funext fun i => i.elim0)))
  ext x
  obtain ⟨F, rfl⟩ := QuotientAddGroup.mk_surjective x
  change (QuotientAddGroup.mk (Finsupp.mapDomain
    (fun z : (truncSphere.X 0).obj k => (truncSphere.X 0).map θ z) F) :
    ReducedLinearization ℤ _ _) = QuotientAddGroup.mk F
  rw [hθ, Finsupp.mapDomain_id]

/-- The positive-degree normalized chains of the constant `A₀` vanish.
Catalogue: ht-con-the-chain-complex-ca-of-a-symmetric-spectrum-of-abelian-grou. -/
theorem isZero_normalized_zero_succ (k : ℕ) :
    IsZero (((normalizedMooreComplex _).obj (truncHZ.levelModule 0)).X (k + 1)) := by
  let X := truncHZ.levelModule 0
  refine @IsZero.of_mono_eq_zero _ _ _ _ _ (NormalizedMooreComplex.objX X (k + 1)).arrow
    (Subobject.arrow_mono _) ?_
  have h0 : (NormalizedMooreComplex.objX X (k + 1)).arrow ≫ X.δ (0 : Fin (k + 1)).succ = 0 := by
    rw [NormalizedMooreComplex.objX_add_one, ← Subobject.factorThru_arrow _ _
      (Subobject.finset_inf_arrow_factors Finset.univ _ (0 : Fin (k + 1)) (by simp)),
      Category.assoc,
      kernelSubobject_arrow_comp, comp_zero]
  have hid : X.δ (0 : Fin (k + 1)).succ ≫ X.σ 0 = 𝟙 _ := by
    rw [SimplicialObject.δ, SimplicialObject.σ, ← Functor.map_comp]
    exact levelModule_zero_map _
  rw [← Category.comp_id (NormalizedMooreComplex.objX X (k + 1)).arrow, ← hid,
    ← Category.assoc, h0]
  exact zero_comp

/-- `(N Aₙ)[-n] = 0` for `n ≥ 2`.
Catalogue: ht-con-the-chain-complex-ca-of-a-symmetric-spectrum-of-abelian-grou. -/
theorem isZero_shifted (n : ℕ) (hn : 2 ≤ n) : IsZero (truncHZ.shiftedNormalized n) := by
  have hN : IsZero ((normalizedMooreComplex _).obj (truncHZ.levelModule n)) :=
    (IsZero.iff_id_eq_zero _).2 (HomologicalComplex.hom_ext _ _ fun k =>
      (isZero_normalized n k (subsingleton_truncHZ n hn _)).eq_of_src _ _)
  exact (shiftFunctor _ (-(n : ℤ))).map_isZero
    ((ComplexShape.embeddingDownNat.extendFunctor _).map_isZero hN)

/-- `(N A₀)[0]` vanishes in degree `-1`.
Catalogue: ht-con-the-chain-complex-ca-of-a-symmetric-spectrum-of-abelian-grou. -/
theorem isZero_source : IsZero ((truncHZ.shiftedNormalized 0).X (-1)) :=
  (isZero_normalized_zero_succ 0).of_iso (truncHZ.shiftedNormalizedXIso 0 1 (-1) (by norm_num))

/-- `(N A₁)[-1]` vanishes in degree `1`.
Catalogue: ht-con-the-chain-complex-ca-of-a-symmetric-spectrum-of-abelian-grou. -/
theorem isZero_target : IsZero ((truncHZ.shiftedNormalized 1).X 1) :=
  (isZero_normalized 1 0 subsingleton_truncHZ_one_zero).of_iso
    (truncHZ.shiftedNormalizedXIso 1 0 1 (by norm_num))

/-- The chain map `(N A₀)[0] → (N A₁)[-1]`, the shuffle transition `N₀A₀ → N₁A₁` in
degree `0` (both complexes vanish in the neighbouring degrees).
Catalogue: ht-con-the-chain-complex-ca-of-a-symmetric-spectrum-of-abelian-grou. -/
noncomputable def transitionMap : truncHZ.shiftedNormalized 0 ⟶ truncHZ.shiftedNormalized 1 where
  f i := if h : i = 0 then (truncHZ.shiftedNormalizedXIso 0 0 i (by simp [h])).hom ≫
      truncHZ.transition 0 0 ≫ (truncHZ.shiftedNormalizedXIso 1 1 i (by simp [h])).inv else 0
  comm' i j hij := by
    have hij : j = i + 1 := hij.symm
    subst hij
    by_cases hi : i = 0
    · subst hi
      exact isZero_target.eq_of_tgt _ _
    · by_cases hj : i + 1 = 0
      · obtain rfl : i = -1 := by omega
        exact isZero_source.eq_of_src _ _
      · simp only [dif_neg hi, dif_neg hj, zero_comp, comp_zero]

/-- The `I`-functor on `m → n`: `𝟙` on `0, 1`, the transition on `0 → 1`, else `0`.
Catalogue: ht-con-the-chain-complex-ca-of-a-symmetric-spectrum-of-abelian-grou. -/
noncomputable def mapAux (m n : ℕ) : truncHZ.shiftedNormalized m ⟶ truncHZ.shiftedNormalized n :=
  match m, n with
  | 0, 0 => 𝟙 _
  | 0, 1 => transitionMap
  | 1, 1 => 𝟙 _
  | _, _ => 0

/-- `mapAux` preserves identities.
Catalogue: ht-con-the-chain-complex-ca-of-a-symmetric-spectrum-of-abelian-grou. -/
theorem mapAux_id (n : ℕ) : mapAux n n = 𝟙 _ := by
  rcases n with _ | _ | n
  · rfl
  · rfl
  · exact (isZero_shifted (n + 2) (by omega)).eq_of_tgt _ _

/-- `mapAux` preserves composition.
Catalogue: ht-con-the-chain-complex-ca-of-a-symmetric-spectrum-of-abelian-grou. -/
theorem mapAux_comp (l m n : ℕ) (hlm : l ≤ m) (hmn : m ≤ n) :
    mapAux l n = mapAux l m ≫ mapAux m n := by
  rcases n with _ | _ | n
  · obtain rfl : m = 0 := by omega
    obtain rfl : l = 0 := by omega
    exact (Category.comp_id _).symm
  · rcases m with _ | _ | m
    · obtain rfl : l = 0 := by omega
      exact (Category.id_comp _).symm
    · rcases l with _ | _ | l
      · exact (Category.comp_id _).symm
      · exact (Category.comp_id _).symm
      · omega
    · omega
  · exact (isZero_shifted (n + 2) (by omega)).eq_of_tgt _ _

/-- `mapAux` on `n → n + 1` is the shuffle transition.
Catalogue: ht-con-the-chain-complex-ca-of-a-symmetric-spectrum-of-abelian-grou. -/
theorem mapAux_succ (n k : ℕ) (i : ℤ) (h : i = n - k) :
    (truncHZ.shiftedNormalizedXIso n k i h).inv ≫ (mapAux n (n + 1)).f i ≫
      (truncHZ.shiftedNormalizedXIso (n + 1) (k + 1) i (by omega)).hom =
        truncHZ.transition n k := by
  rcases n with _ | n
  · rcases k with _ | k
    · obtain rfl : i = 0 := by simpa using h
      have e : (mapAux 0 (0 + 1)).f 0 = (truncHZ.shiftedNormalizedXIso 0 0 0 (by simp)).hom ≫
          truncHZ.transition 0 0 ≫ (truncHZ.shiftedNormalizedXIso 1 1 0 (by simp)).inv := by
        change transitionMap.f 0 = _
        dsimp only [transitionMap]
        rw [dif_pos rfl]
      rw [e]
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id_assoc]
    · exact (isZero_normalized_zero_succ k).eq_of_src _ _
  · exact (isZero_normalized (n + 1 + 1) (k + 1)
      (subsingleton_truncHZ _ (by omega) _)).eq_of_tgt _ _

/-- The identity permutation acts by the identity.
Catalogue: ht-con-the-chain-complex-ca-of-a-symmetric-spectrum-of-abelian-grou. -/
theorem levelAct_one (n : ℕ) : truncHZ.levelAct n 1 = 𝟙 _ := by
  ext k x
  exact ConcreteCategory.congr_hom (NatTrans.congr_app
    (congrArg Iso.hom (map_one (truncHZ.act n))) k) x

/-- `mapAux` on a permutation is `sgn(γ)·N(γ)[-n]`.
Catalogue: ht-con-the-chain-complex-ca-of-a-symmetric-spectrum-of-abelian-grou. -/
theorem mapAux_perm (n : ℕ) (γ : Equiv.Perm (Fin n)) :
    mapAux n n = ((Equiv.Perm.sign γ : ℤˣ) : ℤ) • (shiftFunctor _ (-(n : ℤ))).map
      (HomologicalComplex.extendMap ((normalizedMooreComplex _).map (truncHZ.levelAct n γ))
        ComplexShape.embeddingDownNat) := by
  match n, γ with
  | n + 2, _ => exact (isZero_shifted (n + 2) (by omega)).eq_of_tgt _ _
  | 0, γ =>
    obtain rfl : γ = 1 := Subsingleton.elim _ _
    rw [levelAct_one, CategoryTheory.Functor.map_id, HomologicalComplex.extendMap_id,
      CategoryTheory.Functor.map_id, map_one, Units.val_one, one_smul]
    rfl
  | 1, γ =>
    obtain rfl : γ = 1 := Subsingleton.elim _ _
    rw [levelAct_one, CategoryTheory.Functor.map_id, HomologicalComplex.extendMap_id,
      CategoryTheory.Functor.map_id, map_one, Units.val_one, one_smul]
    rfl

/-- A map of finite parts `m → n` forces `m ≤ n`.
Catalogue: ht-con-the-chain-complex-ca-of-a-symmetric-spectrum-of-abelian-grou. -/
theorem le_of_hom {m n : ℕ}
    (f : (show FinInjOmega.FinitePart from m) ⟶ (show FinInjOmega.FinitePart from n)) :
    m ≤ n := by
  simpa using Fintype.card_le_of_embedding (show Fin m ↪ Fin n from f.hom)

/-- The non-base vertex of `S⁰`.
Catalogue: ht-con-the-chain-complex-ca-of-a-symmetric-spectrum-of-abelian-grou. -/
def sphereZeroVertex : (truncSphere.X 0).obj (op ⦋0⦌) :=
  (some ⟨fun i => i.elim0, fun i => i.elim0⟩ : Option (SSet.OpenCube.{0} 0 (op ⦋0⦌)))

/-- The vertex group `A₀[0] = ℤ̃[S⁰]₀ ≅ ℤ` of `ℤ[τ_{≤1} S]` is non-zero.
Catalogue: ht-con-the-chain-complex-ca-of-a-symmetric-spectrum-of-abelian-grou. -/
theorem nontrivial_truncHZ_zero : ¬ Subsingleton ((truncHZ.X 0).obj (op ⦋0⦌)) := by
  intro h
  have e := h.elim (QuotientAddGroup.mk (Finsupp.single sphereZeroVertex (1 : ℤ))) 0
  obtain ⟨a, ha⟩ := (QuotientAddGroup.eq_zero_iff _).1 e
  have hne : (truncSphere.base 0).app (op ⦋0⦌) PUnit.unit ≠ sphereZeroVertex := fun h =>
    Option.some_ne_none _ (h : (none : Option (SSet.OpenCube.{0} 0 (op ⦋0⦌))) = some _).symm
  have := congrArg (fun F => F sphereZeroVertex) ha
  rw [Finsupp.singleAddHom_apply, Finsupp.single_eq_same] at this
  classical
  rw [Finsupp.single_apply, if_neg hne] at this
  exact zero_ne_one this

/-- The value `(N A₀)[0]` at `0` of the `I`-functor of `ℤ[τ_{≤1} S]` is not `0`.
Catalogue: ht-con-the-chain-complex-ca-of-a-symmetric-spectrum-of-abelian-grou. -/
theorem not_isZero_shiftedNormalized_zero : ¬ IsZero (truncHZ.shiftedNormalized 0) := by
  intro hz
  have h0 : IsZero (((normalizedMooreComplex _).obj (truncHZ.levelModule 0)).X 0) :=
    ((HomologicalComplex.eval _ _ 0).map_isZero hz).of_iso
      (truncHZ.shiftedNormalizedXIso 0 0 0 (by simp)).symm
  have h1 : IsZero ((truncHZ.levelModule 0).obj (op ⦋0⦌)) :=
    h0.of_iso (asIso (⊤ : Subobject ((truncHZ.levelModule 0).obj (op ⦋0⦌))).arrow).symm
  exact nontrivial_truncHZ_zero (ModuleCat.subsingleton_of_isZero h1)

end TruncPrep

/-- Inhabitant of `ChainIFunctor`: the `I`-functor `n ↦ (N Aₙ)[-n]` of `A = ℤ[τ_{≤1} S]`, the
linearized `1`-truncated sphere spectrum: `(N A₀)[0] = ℤ` and `(N A₁)[-1] = ℤ` in degree `0`,
joined by the shuffle transition `N₀A₀ → N₁A₁`; the levels above `1` vanish. Its value at `0` is
non-zero (`TruncPrep.not_isZero_shiftedNormalized_zero`); its colimit `CA` is `0`, as for every
truncated spectrum.
Catalogue: ht-con-the-chain-complex-ca-of-a-symmetric-spectrum-of-abelian-grou. -/
noncomputable def truncChainIFunctor_prepWitness : TruncPrep.truncHZ.ChainIFunctor where
  map {m n} _ := TruncPrep.mapAux m n
  map_id n := TruncPrep.mapAux_id n
  map_comp f g := TruncPrep.mapAux_comp _ _ _ (TruncPrep.le_of_hom f) (TruncPrep.le_of_hom g)
  map_succ n k i h := TruncPrep.mapAux_succ n k i h
  map_perm n γ := TruncPrep.mapAux_perm n γ

end SSet.SymmetricSpectrumAb

namespace InjectionMonoid.DerivedCoinvariants

attribute [local instance high] Rep.hV2

/-- A complex of `ℤM`-modules as an `M`-object of complexes of abelian groups.
Catalogue: ht-con-the-chain-complex-cx-of-a-symmetric-spectrum-of-simplicial-s. -/
noncomputable abbrev repComplexAction (P : CochainComplex (Rep.{0} ℤ InjectionMonoid) ℤ) :
    Action (CochainComplex (ModuleCat.{0} ℤ) ℤ) InjectionMonoid where
  V := ((forget₂ (Rep.{0} ℤ InjectionMonoid) (ModuleCat.{0} ℤ)).mapHomologicalComplex _).obj P
  ρ :=
    { toFun g :=
        { f i := ModuleCat.ofHom ((P.X i).ρ g)
          comm' i j _ := by ext x; exact Rep.hom_comm_apply (P.d i j) g x }
      map_one' := HomologicalComplex.hom_ext _ _ fun i => by
        ext x; exact LinearMap.congr_fun (P.X i).ρ.map_one x
      map_mul' g h := HomologicalComplex.hom_ext _ _ fun i => by
        ext x; exact LinearMap.congr_fun ((P.X i).ρ.map_mul g h) x }

/-- The free `ℤM`-module `ℤ[M]` of rank one, concentrated in cohomological degree `0`.
Catalogue: ht-con-the-chain-complex-cx-of-a-symmetric-spectrum-of-simplicial-s. -/
noncomputable abbrev freeComplex : CochainComplex (Rep.{0} ℤ InjectionMonoid) ℤ :=
  (HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj (Rep.free ℤ InjectionMonoid PUnit)

/-- `ℤ[M]` in degree `0` is bounded above with projective terms, hence K-projective.
Catalogue: ht-con-the-chain-complex-cx-of-a-symmetric-spectrum-of-simplicial-s. -/
instance freeComplex_isKProjective : freeComplex.IsKProjective := by
  have (n : ℤ) : Projective (freeComplex.X n) := by
    by_cases h : n = 0
    · subst h; exact Projective.of_iso (HomologicalComplex.singleObjXSelf _ _ _).symm inferInstance
    · exact (HomologicalComplex.isZero_single_obj_X _ _ _ _ h).projective
  exact CochainComplex.isKProjective_of_projective _ 0

/-- `ℤ ⊗^L_{ℤM} ℤ[M]`; the free module `ℤ[M]` in degree `0` is its own K-projective
replacement, so `P = ℤ[M]` and `π` is the identity quasi-isomorphism.
Catalogue: ht-con-the-chain-complex-cx-of-a-symmetric-spectrum-of-simplicial-s. -/
noncomputable def freeRankOne : DerivedCoinvariants (repComplexAction freeComplex) where
  P := freeComplex
  π := 𝟙 _
  equivariant _ _ := rfl
  quasiIso := quasiIso_of_isIso _

/-- The augmentation `ℤ[M] → ℤ`, summing coefficients.
Catalogue: ht-con-the-chain-complex-cx-of-a-symmetric-spectrum-of-simplicial-s. -/
noncomputable def augmentation :
    (PUnit.{1} →₀ MonoidAlgebra ℤ InjectionMonoid) →ₗ[ℤ] ℤ :=
  Finsupp.lsum ℤ fun _ => (Finsupp.lsum ℤ fun _ => LinearMap.id) ∘ₗ
    (MonoidAlgebra.coeffLinearEquiv ℤ).toLinearMap

/-- The augmentation of a generator `r·h` is `r`.
Catalogue: ht-con-the-chain-complex-cx-of-a-symmetric-spectrum-of-simplicial-s. -/
theorem augmentation_single (i : PUnit.{1}) (h : InjectionMonoid) (r : ℤ) :
    augmentation (Finsupp.single i (MonoidAlgebra.single h r)) = r := by
  simp [augmentation]

/-- `ℤ ⊗_{ℤM} ℤ[M] ≅ ℤ` through the augmentation.
Catalogue: ht-con-the-chain-complex-cx-of-a-symmetric-spectrum-of-simplicial-s. -/
noncomputable def coinvariantsFreeEquiv :
    (Representation.free ℤ InjectionMonoid PUnit.{1}).Coinvariants ≃ₗ[ℤ] ℤ :=
  LinearEquiv.ofLinearMap
    (Representation.Coinvariants.lift _ augmentation fun g => by
      refine Finsupp.lhom_ext' fun _ => MonoidAlgebra.lhom_ext' fun h => LinearMap.ext_ring ?_
      simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, MonoidAlgebra.lsingle_apply,
        Representation.free_single_single, augmentation_single])
    (Representation.Coinvariants.mk _ ∘ₗ Finsupp.lsingle PUnit.unit ∘ₗ
      MonoidAlgebra.lsingle 1)
    (LinearMap.ext_ring (augmentation_single _ _ _))
    (Representation.Coinvariants.hom_ext (Finsupp.lhom_ext' fun ⟨⟩ =>
      MonoidAlgebra.lhom_ext' fun h => LinearMap.ext_ring (by
        change Representation.Coinvariants.mk (Representation.free ℤ InjectionMonoid PUnit.{1})
          (Finsupp.single PUnit.unit (MonoidAlgebra.single 1 (augmentation
            (Finsupp.single PUnit.unit (MonoidAlgebra.single h (1 : ℤ)))))) =
          Representation.Coinvariants.mk (Representation.free ℤ InjectionMonoid PUnit.{1})
            (Finsupp.single PUnit.unit (MonoidAlgebra.single h (1 : ℤ)))
        rw [augmentation_single, ← Representation.Coinvariants.mk_self_apply _ h,
          Representation.free_single_single,
          mul_one])))

/-- `ℤ ⊗^L_{ℤM} ℤ[M]` computed from `freeRankOne` is `ℤ` in degree `0` and zero elsewhere
(`ℤ ⊗_{ℤM} ℤM ≅ ℤ`).
Catalogue: ht-con-the-chain-complex-cx-of-a-symmetric-spectrum-of-simplicial-s. -/
theorem freeRankOne_coinvariants :
    Nonempty ((((Rep.coinvariantsFunctor ℤ InjectionMonoid).mapHomologicalComplex _).obj
      freeRankOne.P).X 0 ≅ ModuleCat.of ℤ ℤ) ∧
    ∀ i ≠ 0, IsZero ((((Rep.coinvariantsFunctor ℤ InjectionMonoid).mapHomologicalComplex _).obj
      freeRankOne.P).X i) :=
  ⟨⟨(Rep.coinvariantsFunctor ℤ InjectionMonoid).mapIso
      (HomologicalComplex.singleObjXSelf _ _ _) ≪≫ coinvariantsFreeEquiv.toModuleIso⟩,
    fun _ hi => (Rep.coinvariantsFunctor ℤ InjectionMonoid).map_isZero
      (HomologicalComplex.isZero_single_obj_X _ _ _ _ hi)⟩

end InjectionMonoid.DerivedCoinvariants

namespace SSet.SymmetricSpectrum

attribute [local instance high] Rep.hV2

/-- Degenerate case: for the trivial spectrum (`ℤ[∗] = 0`) `CX` is acyclic, for every `F` and `D`.
Catalogue: ht-con-the-chain-complex-cx-of-a-symmetric-spectrum-of-simplicial-s. -/
theorem chainComplex_trivial_acyclic (F : (linearizationAb trivialSpectrum).ChainIFunctor)
    (D : InjectionMonoid.DerivedCoinvariants ((linearizationAb trivialSpectrum).chainComplex F)) :
    (trivialSpectrum.chainComplex F D).Acyclic := by
  have hV : IsZero ((linearizationAb trivialSpectrum).chainComplex F).V :=
    (IsZero.iff_id_eq_zero _).2 (colimit.hom_ext fun j =>
      ((linearizationAb trivialSpectrum).isZero_shiftedNormalized (fun _ _ => inferInstance) j).eq_of_src
        _ _)
  have := D.quasiIso
  have := D.kProjective
  have hP' : (((forget₂ (Rep.{0} ℤ InjectionMonoid) (ModuleCat.{0} ℤ)).mapHomologicalComplex
      _).obj D.P).Acyclic := fun i =>
    (HomologicalComplex.exactAt_iff_isZero_homology _ _).2
      (IsZero.of_iso ((HomologicalComplex.exactAt_iff_isZero_homology _ _).1
        (HomologicalComplex.acyclic_of_isZero _ hV i))
        (asIso (HomologicalComplex.homologyMap D.π i)))
  have hP : D.P.Acyclic := fun i =>
    (ShortComplex.exact_map_iff_of_faithful _ (forget₂ (Rep.{0} ℤ InjectionMonoid) _)).1 (hP' i)
  have h := (Rep.coinvariantsFunctor ℤ InjectionMonoid).mapHomotopy
    (CochainComplex.IsKProjective.homotopyZero (𝟙 D.P) hP)
  intro i
  refine (HomologicalComplex.exactAt_iff_isZero_homology _ _).2 ((IsZero.iff_id_eq_zero _).2 ?_)
  have e := h.homologyMap_eq i
  rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_zero,
    HomologicalComplex.homologyMap_id,
    HomologicalComplex.homologyMap_zero] at e
  exact e

end SSet.SymmetricSpectrum

