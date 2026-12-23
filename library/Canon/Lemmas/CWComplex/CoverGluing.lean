/-
Lemmas only: the gluing formula for the Milnor torsion of a union of two pieces.
-/
import Canon.Lemmas.Algebra.Homology.ElementwiseProd
import Canon.Lemmas.CWComplex.TorsionGluing
import Canon.Lemmas.SingularHomology.MayerVietoris
import Canon.Lemmas.Torsion.ProdTorsion

/-!
# Equivariant chains of a union of two pieces

Let a group `G` act on `E`, and let `A`, `B` be equivariantly embedded in `E` with interiors
covering it, `W` their intersection.  Over the group algebra the sequence
`S(W) → S(A) × S(B) → S_small(E)` is short exact and the small chains include into the singular
chains of `E` bijectively on homology.  So for a maximal abelian covering of a finite CW complex
`X` the Milnor torsion of `X` is `± h τ(Q) τ(Q') / τ(P)` for based free complexes `Q`, `Q'`, `P`
computing the chains over the two pieces and over their intersection.

## Main results

* `Topology.RelCWComplex.exists_eq_of_map_add_map_eq_zero`: exactness in the middle;
* `Topology.RelCWComplex.injectiveOnHomology_rangeι`,
  `Topology.RelCWComplex.surjectiveOnHomology_rangeι`: small chains;
* `Topology.CWComplex.IsMilnorTorsion.exists_eq_mul_div_of_union`: the gluing formula.
-/

open CategoryTheory Limits Set AlgebraicTopology Simplicial Opposite ChainComplex

universe u v w

namespace AlgebraicTopology

variable (R : Type v) [CommRing R] {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-- Induced maps on chains are push-forwards of finitely supported functions on simplices. -/
theorem singularChainLinearEquivFinsupp_singularChainMap (f : C(X, Y)) (n : ℕ)
    (x : (singularChainComplexB R X).X n) :
    singularChainLinearEquivFinsupp R Y n (((singularChainMap R f).f n).hom x) =
      Finsupp.mapDomain ((TopCat.toSSet.map (TopCat.ofHom f)).app (op ⦋n⦌))
        (singularChainLinearEquivFinsupp R X n x) := by
  have key : (singularChainLinearEquivFinsupp R Y n).toLinearMap ∘ₗ
      ((singularChainMap R f).f n).hom =
      Finsupp.lmapDomain R R ((TopCat.toSSet.map (TopCat.ofHom f)).app (op ⦋n⦌)) ∘ₗ
        (singularChainLinearEquivFinsupp R X n).toLinearMap := by
    refine singularChain_linearMap_ext R fun σ => ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Finsupp.lmapDomain_apply]
    rw [map_singularSimplexChain, singularChainLinearEquivFinsupp_singularSimplexChain,
      singularChainLinearEquivFinsupp_singularSimplexChain, Finsupp.mapDomain_single]
  exact LinearMap.congr_fun key x

/-- A simplex inside the image of an embedding is the image of a simplex. -/
theorem exists_toSSet_map_eq {f : C(X, Y)} (hf : Topology.IsEmbedding f) {n : SimplexCategoryᵒᵖ}
    {σ : (TopCat.toSSet.obj (TopCat.of Y)).obj n}
    (h : Set.range (TopCat.toSSetObjEquiv (TopCat.of Y) n σ) ⊆ Set.range f) :
    ∃ τ, (TopCat.toSSet.map (TopCat.ofHom f)).app n τ = σ := by
  choose g hg using fun z => h ⟨z, rfl⟩
  refine ⟨(TopCat.toSSetObjEquiv (TopCat.of X) n).symm ⟨g, hf.isInducing.continuous_iff.2 ?_⟩,
    (TopCat.toSSetObjEquiv (TopCat.of Y) n).injective (ContinuousMap.ext fun z => ?_)⟩
  · have e : f ∘ g = TopCat.toSSetObjEquiv (TopCat.of Y) n σ := funext hg
    rw [e]
    exact map_continuous _
  · exact hg z

theorem injective_toSSet_map_app {f : C(X, Y)} (hf : Function.Injective f)
    (n : SimplexCategoryᵒᵖ) :
    Function.Injective ((TopCat.toSSet.map (TopCat.ofHom f)).app n) := fun a b h => by
  apply (TopCat.toSSetObjEquiv (TopCat.of X) n).injective
  refine ContinuousMap.ext fun z => hf ?_
  exact congrArg (fun c => TopCat.toSSetObjEquiv (TopCat.of Y) n c z) h

end AlgebraicTopology

namespace Topology.RelCWComplex

variable (R : Type v) [CommRing R] {E A B W : Type u} [TopologicalSpace E] [TopologicalSpace A]
  [TopologicalSpace B] [TopologicalSpace W] {G : Type w} [Group G] [MulAction G E]
  [MulAction G A] [MulAction G B] [MulAction G W] [ContinuousConstSMul G E]
  [ContinuousConstSMul G A] [ContinuousConstSMul G B] [ContinuousConstSMul G W]

/-- The map of equivariant singular chains induced by an equivariant map. -/
noncomputable def equivariantChainMap (f : C(A, E))
    (hf : ∀ (g : G) (x : A), f (g • x) = g • f x) :
    equivariantSingularComplex R A G ⟶ equivariantSingularComplex R E G where
  f n := ModuleCat.ofHom
    { toFun := fun x => ((singularChainMap R f).f n).hom x
      map_add' := fun x y => map_add _ x y
      map_smul' := fun r x =>
        Rep.to_Module_monoidAlgebra_map_aux _ _ (singularRepresentation R A G n)
          (singularRepresentation R E G n) ((singularChainMap R f).f n).hom
          (fun g => by
            have h : singularChainMap R (smulMap G g : C(A, A)) ≫ singularChainMap R f =
                singularChainMap R f ≫ singularChainMap R (smulMap G g : C(E, E)) := by
              rw [← singularChainMap_comp, ← singularChainMap_comp]
              exact congrArg _ (ContinuousMap.ext fun x => hf g x)
            exact LinearMap.ext fun x => congrArg (fun φ => (φ.f n).hom x) h)
          r x }
  comm' := by
    intro i j hij
    obtain rfl : j + 1 = i := hij
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    refine (singularRepresentation R E G j).asModuleEquiv.injective ?_
    refine (singularChainOf_d _).trans ?_
    refine (congrArg (fun φ => φ.hom (singularChainOf x))
      ((singularChainMap R f).comm (j + 1) j)).trans ?_
    exact congrArg ((singularChainMap R f).f j).hom (singularChainOf_d x).symm

theorem singularChainOf_equivariantChainMap (f : C(A, E))
    (hf : ∀ (g : G) (x : A), f (g • x) = g • f x) (n : ℕ)
    (x : (equivariantSingularComplex R A G).X n) :
    singularChainOf (((equivariantChainMap R f hf).f n).hom x) =
      ((singularChainMap R f).f n).hom (singularChainOf x) :=
  rfl

/-- An equivariant injection induces injections on equivariant chains. -/
theorem injective_equivariantChainMap {f : C(A, E)} (hf : Function.Injective f)
    (hg : ∀ (g : G) (x : A), f (g • x) = g • f x) (n : ℕ) :
    Function.Injective ((equivariantChainMap R f hg).f n).hom :=
  injective_singularChainMap_f R f hf n

variable {jA : C(A, E)} {jB : C(B, E)} {iA : C(W, A)} {iB : C(W, B)}

/-- **Exactness in the middle**: chains of the two pieces with sum `0` in `E` come from the
intersection. -/
theorem exists_eq_of_map_add_map_eq_zero (hA : IsEmbedding jA) (hB : IsEmbedding jB)
    (hcomm : jA.comp iA = jB.comp iB) (hW : IsEmbedding (jA.comp iA))
    (hWrange : range jA ∩ range jB ⊆ range (jA.comp iA)) (n : ℕ)
    (x : (singularChainComplexB R A).X n) (y : (singularChainComplexB R B).X n)
    (h : ((singularChainMap R jA).f n).hom x + ((singularChainMap R jB).f n).hom y = 0) :
    ∃ z, ((singularChainMap R iA).f n).hom z = x ∧
      -((singularChainMap R iB).f n).hom z = y := by
  classical
  set eA := singularChainLinearEquivFinsupp R A n
  set eW := singularChainLinearEquivFinsupp R W n
  set FA := (TopCat.toSSet.map (TopCat.ofHom jA)).app (op ⦋n⦌)
  set FB := (TopCat.toSSet.map (TopCat.ofHom jB)).app (op ⦋n⦌)
  set Fi := (TopCat.toSSet.map (TopCat.ofHom iA)).app (op ⦋n⦌)
  have hinjA : Function.Injective FA := injective_toSSet_map_app hA.injective _
  have hinjW := injective_toSSet_map_app (f := jA.comp iA) hW.injective (op ⦋n⦌)
  have h' := congrArg (singularChainLinearEquivFinsupp R E n) h
  rw [map_add, map_zero, singularChainLinearEquivFinsupp_singularChainMap,
    singularChainLinearEquivFinsupp_singularChainMap, add_eq_zero_iff_eq_neg] at h'
  -- a simplex of the support of `x` lies in both pieces
  have hsupp : ∀ σ ∈ (eA x).support, ∃ τ, Fi τ = σ := by
    intro σ hσ
    have h1 : FA σ ∈ (Finsupp.mapDomain FA (eA x)).support := by
      rw [Finsupp.mem_support_iff, Finsupp.mapDomain_apply hinjA]
      exact Finsupp.mem_support_iff.1 hσ
    rw [h', Finsupp.support_neg] at h1
    obtain ⟨ρ, -, hρ⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support h1)
    obtain ⟨τ, hτ⟩ := exists_toSSet_map_eq hW (σ := FA σ) (by
      rintro _ ⟨z, rfl⟩
      exact hWrange ⟨⟨_, rfl⟩, by rw [← hρ]; exact ⟨_, rfl⟩⟩)
    exact ⟨τ, hinjA hτ⟩
  have hz : ∃ w, Finsupp.mapDomain Fi w = eA x := by
    refine ⟨Finsupp.comapDomain Fi (eA x) fun a _ b _ hab => hinjW (congrArg FA hab),
      Finsupp.mapDomain_comapDomain Fi (fun a b hab => hinjW (congrArg FA hab)) _ ?_⟩
    exact fun σ hσ => hsupp σ hσ
  obtain ⟨w, hw⟩ := hz
  refine ⟨eW.symm w, eA.injective ?_, ?_⟩
  · rw [singularChainLinearEquivFinsupp_singularChainMap, LinearEquiv.apply_symm_apply]
    exact hw
  · have hx : ((singularChainMap R iA).f n).hom (eW.symm w) = x := eA.injective (by
      rw [singularChainLinearEquivFinsupp_singularChainMap, LinearEquiv.apply_symm_apply]
      exact hw)
    apply injective_singularChainMap_f R jB hB.injective n
    rw [map_neg, neg_eq_iff_add_eq_zero, ← h]
    congr 1
    rw [← hx]
    have hc : singularChainMap R iA ≫ singularChainMap R jA =
        singularChainMap R iB ≫ singularChainMap R jB := by
      rw [← singularChainMap_comp, ← singularChainMap_comp, hcomm]
    exact (congrArg (fun φ => (φ.f n).hom (eW.symm w)) hc).symm

omit [MulAction G E] [ContinuousConstSMul G E] in
/-- The chains of the intersection inject into those of the two pieces. -/
theorem injective_prodLift_neg (hW : IsEmbedding (jA.comp iA))
    (giA : ∀ (g : G) (x : W), iA (g • x) = g • iA x)
    (giB : ∀ (g : G) (x : W), iB (g • x) = g • iB x) (n : ℕ) :
    Function.Injective ((prodLift (equivariantChainMap R iA giA)
      (-equivariantChainMap R iB giB)).f n).hom := fun _ _ hxy =>
  injective_equivariantChainMap R (f := iA)
    (fun _ _ hab => hW.injective (congrArg jA hab)) giA n (congrArg Prod.fst hxy)

/-- The kernel of the sum map is the image of the chains of the intersection. -/
theorem range_prodLift_neg_eq_ker (hA : IsEmbedding jA) (hB : IsEmbedding jB)
    (hcomm : jA.comp iA = jB.comp iB) (hW : IsEmbedding (jA.comp iA))
    (hWrange : range jA ∩ range jB ⊆ range (jA.comp iA))
    (gA : ∀ (g : G) (x : A), jA (g • x) = g • jA x)
    (gB : ∀ (g : G) (x : B), jB (g • x) = g • jB x)
    (giA : ∀ (g : G) (x : W), iA (g • x) = g • iA x)
    (giB : ∀ (g : G) (x : W), iB (g • x) = g • iB x) (n : ℕ) :
    LinearMap.range ((prodLift (equivariantChainMap R iA giA)
        (-equivariantChainMap R iB giB)).f n).hom =
      LinearMap.ker ((toRange (prodDesc (equivariantChainMap R jA gA)
        (equivariantChainMap R jB gB))).f n).hom := by
  rw [ker_toRange]
  refine le_antisymm ?_ ?_
  · rintro _ ⟨z, rfl⟩
    refine LinearMap.mem_ker.2 ?_
    show ((equivariantChainMap R jA gA).f n).hom (((equivariantChainMap R iA giA).f n).hom z) +
      ((equivariantChainMap R jB gB).f n).hom (-((equivariantChainMap R iB giB).f n).hom z) = 0
    rw [map_neg, ← sub_eq_add_neg, sub_eq_zero]
    refine (singularRepresentation R E G n).asModuleEquiv.injective ?_
    exact congrArg (fun φ => (φ.f n).hom (singularChainOf z))
      (show singularChainMap R iA ≫ singularChainMap R jA =
        singularChainMap R iB ≫ singularChainMap R jB by
          rw [← singularChainMap_comp, ← singularChainMap_comp, hcomm])
  · rintro ⟨x, y⟩ hxy
    obtain ⟨z, hz, hz'⟩ := exists_eq_of_map_add_map_eq_zero R hA hB hcomm hW hWrange n
      (singularChainOf x) (singularChainOf y) (congrArg singularChainOf hxy)
    refine ⟨(singularRepresentation R W G n).asModuleEquiv.symm z, Prod.ext ?_ ?_⟩
    · exact hz
    · exact hz'

section Small

/-- The chains small for the two pieces are the images of the chains of the pieces. -/
theorem range_smallSubcomplex_eq (hA : IsEmbedding jA) (hB : IsEmbedding jB) (n : ℕ) :
    LinearMap.range ((SSet.chainComplexMap (SingularHomology.smallSubcomplex (TopCat.of E)
        {range jA, range jB}).ι (ModuleCat.of R (ULift.{u} R) : ModuleCat.{max u v} R)).f n).hom =
      LinearMap.range ((singularChainMap R jA).f n).hom ⊔
        LinearMap.range ((singularChainMap R jB).f n).hom := by
  set S := SingularHomology.smallSubcomplex (TopCat.of E) {range jA, range jB}
  set ι := (SSet.chainComplexMap S.ι (ModuleCat.of R (ULift.{u} R) : ModuleCat.{max u v} R)).f n
  set U := LinearMap.range ((singularChainMap R jA).f n).hom ⊔
        LinearMap.range ((singularChainMap R jB).f n).hom
  have hgen : ∀ σ : S.toSSet _⦋n⦌, singularSimplexChain R σ.1 ∈ U := by
    rintro ⟨σ, V, hV, hσ⟩
    rcases hV with rfl | rfl
    · obtain ⟨τ, rfl⟩ := exists_toSSet_map_eq hA hσ
      exact Submodule.mem_sup_left ⟨_, map_singularSimplexChain R jA τ⟩
    · obtain ⟨τ, rfl⟩ := exists_toSSet_map_eq hB hσ
      exact Submodule.mem_sup_right ⟨_, map_singularSimplexChain R jB τ⟩
  have key : ∀ σ : S.toSSet _⦋n⦌, ι.hom ((S.toSSet.ιChainComplex (R := (ModuleCat.of R
      (ULift.{u} R) : ModuleCat.{max u v} R)) σ).hom (ULift.up 1)) = singularSimplexChain R σ.1 :=
    fun σ => congrArg (fun φ => φ.hom (ULift.up 1)) (SSet.ι_chainComplexMap_f _ _ S.ι
      (ModuleCat.of R (ULift.{u} R) : ModuleCat.{max u v} R) σ)
  refine le_antisymm ?_ (sup_le ?_ ?_)
  · have h0 : ι ≫ ModuleCat.ofHom U.mkQ = 0 := by
      refine SSet.chainComplex_hom_ext fun σ => ?_
      refine ModuleCat.hom_ext (LinearMap.ext fun (r : ULift.{u} R) => ?_)
      refine (Submodule.Quotient.mk_eq_zero U).2 ?_
      have e : ι.hom ((S.toSSet.ιChainComplex (R := (ModuleCat.of R (ULift.{u} R) :
          ModuleCat.{max u v} R)) σ).hom r) =
          r.down • singularSimplexChain R (σ : (TopCat.toSSet.obj (TopCat.of E)) _⦋n⦌) := by
        rw [← key σ]
        refine (congrArg (fun s => ι.hom ((S.toSSet.ιChainComplex (R := (ModuleCat.of R
          (ULift.{u} R) : ModuleCat.{max u v} R)) σ).hom s))
          (show r = r.down • (ULift.up 1 : ULift.{u} R) from
            ULift.ext _ _ (mul_one r.down).symm)).trans ?_
        exact (congrArg ι.hom (map_smul _ _ _)).trans (map_smul _ _ _)
      exact (congrArg (· ∈ U) e).mpr (U.smul_mem r.down (hgen σ))
    rintro _ ⟨x, rfl⟩
    exact (Submodule.Quotient.mk_eq_zero U).1 (congrArg (fun φ => φ.hom x) h0)
  all_goals
    rintro _ ⟨x, rfl⟩
    refine (Submodule.Quotient.mk_eq_zero _).1 ?_
    refine LinearMap.congr_fun (f := (LinearMap.range ι.hom).mkQ ∘ₗ _) (g := 0)
      (singularChain_linearMap_ext R fun τ => ?_) x
    refine (Submodule.Quotient.mk_eq_zero _).2 ?_
    refine ⟨_, (key ⟨_, ?_⟩).trans (map_singularSimplexChain R _ τ).symm⟩
  · exact ⟨range jA, Or.inl rfl, by rintro _ ⟨z, rfl⟩; exact ⟨_, rfl⟩⟩
  · exact ⟨range jB, Or.inr rfl, by rintro _ ⟨z, rfl⟩; exact ⟨_, rfl⟩⟩

/-- In a chain complex of modules homotopic maps differ on a cycle by a boundary. -/
theorem exists_eq_add_d_of_homotopy {S : Type v} [Ring S]
    {C D : ChainComplex (ModuleCat.{max u v} S) ℕ} {f g : C ⟶ D} (h : Homotopy f g) {n : ℕ}
    {x : C.X n} (hx : ChainComplex.IsChainCycle C n x) :
    (f.f n).hom x = (D.d (n + 1) n).hom ((h.hom n (n + 1)).hom x) + (g.f n).hom x := by
  rw [h.comm n, ModuleCat.hom_add, ModuleCat.hom_add, LinearMap.add_apply, LinearMap.add_apply,
    Homotopy.prevD_chainComplex]
  cases n with
  | zero => rw [Homotopy.dNext_zero_chainComplex]; exact congrArg (· + _) (zero_add _)
  | succ n =>
    rw [Homotopy.dNext_succ_chainComplex, ModuleCat.hom_comp, LinearMap.comp_apply,
      show (C.d (n + 1) n).hom x = 0 from hx, map_zero, zero_add]
    rfl

/-- The small chains include injectively. -/
theorem exists_retraction_smallSubcomplex (U : Set (Set E)) (n : ℕ) :
    ∃ r, (SSet.chainComplexMap (SingularHomology.smallSubcomplex (TopCat.of E) U).ι
      (ModuleCat.of R (ULift.{u} R) : ModuleCat.{max u v} R)).f n ≫ r = 𝟙 _ := by
  classical
  refine ⟨Sigma.desc fun σ =>
    if h : σ ∈ (SingularHomology.smallSubcomplex (TopCat.of E) U).obj (op ⦋n⦌) then
      SSet.ιChainComplex _ ⟨σ, h⟩ else 0, SSet.chainComplex_hom_ext fun σ => ?_⟩
  refine ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    (SSet.ι_chainComplexMap_f _ _ _ _ σ)).trans ?_)).trans (Category.comp_id _).symm
  exact (Sigma.ι_desc _ _).trans (dif_pos σ.2)

/-- A chain of the sum of the images of two equivariant maps is small. -/
theorem exists_small_eq (hA : IsEmbedding jA) (hB : IsEmbedding jB)
    (gA : ∀ (g : G) (x : A), jA (g • x) = g • jA x)
    (gB : ∀ (g : G) (x : B), jB (g • x) = g • jB x) (n : ℕ)
    (x : (equivariantSingularComplex R E G).X n) :
    x ∈ LinearMap.range ((prodDesc (equivariantChainMap R jA gA)
        (equivariantChainMap R jB gB)).f n).hom ↔
      singularChainOf x ∈ LinearMap.range ((SSet.chainComplexMap
        (SingularHomology.smallSubcomplex (TopCat.of E) {range jA, range jB}).ι
        (ModuleCat.of R (ULift.{u} R) : ModuleCat.{max u v} R)).f n).hom := by
  refine Iff.trans ?_ ((SetLike.ext_iff.1 (range_smallSubcomplex_eq R hA hB n)
    (singularChainOf x)).symm)
  refine Iff.trans ?_ Submodule.mem_sup.symm
  constructor
  · rintro ⟨⟨a, b⟩, rfl⟩
    exact ⟨_, ⟨singularChainOf a, rfl⟩, _, ⟨singularChainOf b, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, h⟩
    refine ⟨((singularRepresentation R A G n).asModuleEquiv.symm a,
      (singularRepresentation R B G n).asModuleEquiv.symm b), ?_⟩
    exact (singularRepresentation R E G n).asModuleEquiv.injective h

/-- Small chains include injectively on homology. -/
theorem injectiveOnHomology_rangeι (hA : IsEmbedding jA) (hB : IsEmbedding jB)
    (gA : ∀ (g : G) (x : A), jA (g • x) = g • jA x)
    (gB : ∀ (g : G) (x : B), jB (g • x) = g • jB x)
    (hcov : interior (range jA) ∪ interior (range jB) = univ) :
    InjectiveOnHomology (rangeι
      (prodDesc (equivariantChainMap R jA gA) (equivariantChainMap R jB gB))) := by
  have h𝒰 : ⋃ V ∈ ({range jA, range jB} : Set (Set E)), interior V = univ := by
    rw [biUnion_pair, hcov]
  set e := SingularHomology.smallSimplicesHomotopyEquiv (TopCat.of E) {range jA, range jB} h𝒰
    (ModuleCat.of R (ULift.{u} R) : ModuleCat.{max u v} R)
  rintro n ⟨c, hc'⟩ hc ⟨w, hw⟩
  obtain ⟨c₀, hc₀⟩ := (exists_small_eq R hA hB gA gB n c).1 hc'
  have hcyc : ChainComplex.IsChainCycle _ n c₀ := by
    cases n with
    | zero => trivial
    | succ k =>
      obtain ⟨r, hr⟩ := exists_retraction_smallSubcomplex R {range jA, range jB} k
      have hinj : Function.Injective (e.hom.f k).hom := Function.LeftInverse.injective
        (g := r.hom) fun x => congrArg (fun φ => φ.hom x) hr
      refine hinj ((map_d_apply e.hom k c₀).trans ?_)
      rw [map_zero]
      refine (congrArg ((singularChainComplexB R E).d (k + 1) k).hom hc₀).trans ?_
      refine (singularChainOf_d c).symm.trans ?_
      exact congrArg singularChainOf (congrArg Subtype.val hc)
  have h1 := exists_eq_add_d_of_homotopy e.homotopyHomInvId hcyc
  have h2 : ((e.hom ≫ e.inv).f n).hom c₀ =
      ((SingularHomology.smallSubcomplex (TopCat.of E) {range jA, range jB}).toSSet.chainComplex
        (ModuleCat.of R (ULift.{u} R) : ModuleCat.{max u v} R)).d (n + 1) n
        ((e.inv.f (n + 1)).hom (singularChainOf w)) := by
    refine (congrArg (e.inv.f n).hom (hc₀.trans ((congrArg singularChainOf hw).trans
      (singularChainOf_d w)))).trans ?_
    exact map_d_apply e.inv n (singularChainOf w)
  set h := (e.homotopyHomInvId.hom n (n + 1)).hom c₀
  obtain ⟨v, hv⟩ : ∃ v, c₀ = ((SingularHomology.smallSubcomplex (TopCat.of E)
      {range jA, range jB}).toSSet.chainComplex
        (ModuleCat.of R (ULift.{u} R) : ModuleCat.{max u v} R)).d (n + 1) n v := by
    refine ⟨(e.inv.f (n + 1)).hom (singularChainOf w) - h, ?_⟩
    rw [map_sub, ← h2, eq_sub_iff_add_eq, add_comm]
    exact h1.symm
  refine ⟨⟨(singularRepresentation R E G (n + 1)).asModuleEquiv.symm ((e.hom.f (n + 1)).hom v),
    (exists_small_eq R hA hB gA gB (n + 1) _).2
      ⟨v, (LinearEquiv.apply_symm_apply _ _).symm⟩⟩, Subtype.ext ?_⟩
  refine (singularRepresentation R E G n).asModuleEquiv.injective ?_
  refine hc₀.symm.trans (Eq.trans ?_ (singularChainOf_d _).symm)
  refine (congrArg (e.hom.f n).hom hv).trans ((map_d_apply e.hom n v).trans ?_)
  exact congrArg _ (LinearEquiv.apply_symm_apply _ _).symm

/-- Small chains include surjectively on homology. -/
theorem surjectiveOnHomology_rangeι (hA : IsEmbedding jA) (hB : IsEmbedding jB)
    (gA : ∀ (g : G) (x : A), jA (g • x) = g • jA x)
    (gB : ∀ (g : G) (x : B), jB (g • x) = g • jB x)
    (hcov : interior (range jA) ∪ interior (range jB) = univ) :
    SurjectiveOnHomology (rangeι
      (prodDesc (equivariantChainMap R jA gA) (equivariantChainMap R jB gB))) := by
  have h𝒰 : ⋃ V ∈ ({range jA, range jB} : Set (Set E)), interior V = univ := by
    rw [biUnion_pair, hcov]
  set e := SingularHomology.smallSimplicesHomotopyEquiv (TopCat.of E) {range jA, range jB} h𝒰
    (ModuleCat.of R (ULift.{u} R) : ModuleCat.{max u v} R)
  intro n r hr
  have hr' : ChainComplex.IsChainCycle (singularChainComplexB R E) n (singularChainOf r) := by
    cases n with
    | zero => trivial
    | succ k =>
      refine (singularChainOf_d r).symm.trans ?_
      exact (congrArg singularChainOf hr).trans (map_zero _)
  have h1 := exists_eq_add_d_of_homotopy e.homotopyInvHomId hr'
  set s := (e.homotopyInvHomId.hom n (n + 1)).hom (singularChainOf r)
  have hc := hr'.map e.inv
  refine ⟨⟨(singularRepresentation R E G n).asModuleEquiv.symm
      ((e.hom.f n).hom ((e.inv.f n).hom (singularChainOf r))),
    (exists_small_eq R hA hB gA gB n _).2 ⟨_, (LinearEquiv.apply_symm_apply _ _).symm⟩⟩,
    -(singularRepresentation R E G (n + 1)).asModuleEquiv.symm s, ?_, ?_⟩
  · cases n with
    | zero => trivial
    | succ k =>
      refine Subtype.ext ((singularRepresentation R E G k).asModuleEquiv.injective ?_)
      refine (singularChainOf_d _).trans ?_
      refine (congrArg _ (LinearEquiv.apply_symm_apply _ _)).trans ?_
      exact (hc.map e.hom).trans (map_zero _).symm
  · refine (singularRepresentation R E G n).asModuleEquiv.injective ?_
    refine Eq.trans ?_ (map_add (singularRepresentation R E G n).asModuleEquiv _ _).symm
    refine Eq.trans ?_ (congrArg₂ (· + ·) (LinearEquiv.apply_symm_apply _ _).symm
      (singularChainOf_d _).symm)
    have hneg : singularChainOf (-((singularRepresentation R E G (n + 1)).asModuleEquiv.symm s :)
        : (equivariantSingularComplex R E G).X (n + 1)) = -s :=
      (map_neg (singularRepresentation R E G (n + 1)).asModuleEquiv _).trans
        (congrArg Neg.neg (LinearEquiv.apply_symm_apply _ _))
    let z : (singularChainComplexB R E).X n :=
      (e.hom.f n).hom ((e.inv.f n).hom (singularChainOf r))
    let d := ((singularChainComplexB R E).d (n + 1) n).hom
    have h1' : z = d s + singularChainOf r := h1
    have hd : d (singularChainOf (-((singularRepresentation R E G (n + 1)).asModuleEquiv.symm s :)
        : (equivariantSingularComplex R E G).X (n + 1))) = -d s :=
      (congrArg d hneg).trans (map_neg d s)
    show singularChainOf r = z + d (singularChainOf _)
    refine Eq.trans ?_ (congrArg (z + ·) hd).symm
    exact ((congrArg (· + -d s) h1').trans (add_neg_cancel_comm _ _)).symm

end Small

end Topology.RelCWComplex

namespace Topology.CWComplex.IsMilnorTorsion

open Topology.RelCWComplex

variable {X : Type u} [TopologicalSpace X] [ConnectedSpace X] [T2Space X]
  [CWComplex (Set.univ : Set X)] [Finite (Set.univ : Set X)]

/-- **The gluing formula for a union of two pieces.**  For a maximal abelian covering `E` of `X`,
invariant pieces with interiors covering `E`, and based free complexes computing their chains and
those of their intersection, the last acyclic over the fraction field, the torsion of `X` is
`± h τ(Q) τ(Q') / τ(P)`. -/
theorem exists_eq_mul_div_of_union
    {E : Type u} [TopologicalSpace E]
    [AddAction (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)) E] [ContinuousConstSMul (Multiplicative
      (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X))) E]
    {p : C(E, X)} (hp : IsMaximalAbelianCovering p) {τ} (h : IsMilnorTorsion (X := X) τ)
    {A B W : Type u} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace W]
    [MulAction (Multiplicative (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X))) A]
    [MulAction (Multiplicative (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X))) B]
    [MulAction (Multiplicative (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X))) W]
    [ContinuousConstSMul (Multiplicative (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X))) A]
    [ContinuousConstSMul (Multiplicative (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X))) B]
    [ContinuousConstSMul (Multiplicative (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X))) W]
    {jA : C(A, E)} {jB : C(B, E)} {iA : C(W, A)} {iB : C(W, B)}
    (hA : IsEmbedding jA) (hB : IsEmbedding jB) (hW : IsEmbedding (jA.comp iA))
    (hcomm : jA.comp iA = jB.comp iB) (hWrange : range jA ∩ range jB ⊆ range (jA.comp iA))
    (hcov : interior (range jA) ∪ interior (range jB) = univ)
    (gA : ∀ (g : Multiplicative (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X))) (x : A), jA (g • x) = g • jA x)
    (gB : ∀ (g : Multiplicative (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X))) (x : B), jB (g • x) = g • jB x)
    (giA : ∀ (g : Multiplicative (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X))) (x : W), iA (g • x) = g • iA x)
    (giB : ∀ (g : Multiplicative (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X))) (x : W), iB (g • x) = g • iB x)
    {P Q Q' : ChainComplex (ModuleCat.{u} (MonoidAlgebra ℤ (Multiplicative
      (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X))))) ℕ}
    {g₀ : P ⟶ equivariantSingularComplex ℤ W (Multiplicative
      (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)))} (hi₀ : InjectiveOnHomology g₀)
    (hs₀ : SurjectiveOnHomology g₀)
    {g₁ : Q ⟶ equivariantSingularComplex ℤ A (Multiplicative
      (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)))} (hi₁ : InjectiveOnHomology g₁)
    (hs₁ : SurjectiveOnHomology g₁)
    {g₂ : Q' ⟶ equivariantSingularComplex ℤ B (Multiplicative
      (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)))} (hi₂ : InjectiveOnHomology g₂)
    (hs₂ : SurjectiveOnHomology g₂)
    {N₀ N₁ N₂ : ℕ → ℕ}
    (c : ∀ n, Module.Basis (Fin (N₀ n)) (MonoidAlgebra ℤ (Multiplicative
      (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)))) (P.X n))
    (b : ∀ n, Module.Basis (Fin (N₁ n)) (MonoidAlgebra ℤ (Multiplicative
      (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)))) (Q.X n))
    (b' : ∀ n, Module.Basis (Fin (N₂ n)) (MonoidAlgebra ℤ (Multiplicative
      (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)))) (Q'.X n))
    (m : ℕ) (hm₀ : ∀ i, m < i → N₀ i = 0) (hm₁ : ∀ i, m < i → N₁ i = 0)
    (hm₂ : ∀ i, m < i → N₂ i = 0)
    (hP : Torsion.acyclicTorsion (ExtendScalars.complex (milnorHom X) P)
      (fun n => ExtendScalars.basis (milnorHom X) (c n)) ≠ 0) :
    ∃ (ε : ℤˣ) (x : Multiplicative
      ((((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)) ⧸
      AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)))),
      τ = ((ε : ℤ) : FractionRing _) * algebraMap _ _ (MonoidAlgebra.of ℤ _ x) *
        (Torsion.acyclicTorsion (ExtendScalars.complex (milnorHom X) Q)
            (fun n => ExtendScalars.basis (milnorHom X) (b n)) *
          Torsion.acyclicTorsion (ExtendScalars.complex (milnorHom X) Q')
            (fun n => ExtendScalars.basis (milnorHom X) (b' n)) *
          (Torsion.acyclicTorsion (ExtendScalars.complex (milnorHom X) P)
            (fun n => ExtendScalars.basis (milnorHom X) (c n)))⁻¹) := by
  obtain ⟨ε, x, hx⟩ := exists_eq_mul_div_of_shortExact hp h _ _
    (injective_prodLift_neg ℤ hW giA giB) (surjective_toRange _)
    (range_prodLift_neg_eq_ker ℤ hA hB hcomm hW hWrange gA gB giA giB)
    (injectiveOnHomology_rangeι ℤ hA hB gA gB hcov)
    (surjectiveOnHomology_rangeι ℤ hA hB gA gB hcov)
    hi₀ hs₀ (hi₁.prodMap hi₂) (hs₁.prodMap hs₂) c (Torsion.prodBasis b b') m
    (fun j hj => by rw [hm₁ j hj, hm₂ j hj]) hm₀ hP
  obtain ⟨δ, hδ⟩ := Torsion.exists_acyclicTorsion_extendScalars_prod_eq (milnorHom X) b b' m
    hm₁ hm₂
  refine ⟨ε * δ, x, hx.trans ?_⟩
  rw [hδ, Units.val_mul, Int.cast_mul]
  ring

end Topology.CWComplex.IsMilnorTorsion
