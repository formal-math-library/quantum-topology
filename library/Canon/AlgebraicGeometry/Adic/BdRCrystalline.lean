import Canon.RingTheory.Koszul.Endomorphism
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
import Mathlib.Algebra.Homology.Embedding.CochainComplex
import Mathlib.Algebra.Homology.HomologicalComplexLimits
import Mathlib.CategoryTheory.Sites.Abelian
import Mathlib.LinearAlgebra.ExteriorPower.Basic
import Mathlib.RingTheory.AdicCompletion.Algebra
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.RingTheory.Localization.Away.Basic


noncomputable section

open CategoryTheory Limits TensorProduct

universe u

namespace Algebra.TensorProduct

variable (S₁ : Type u) {S₂ S₃ : Type u} [CommRing S₁] [CommRing S₂] [CommRing S₃]
  [Algebra S₁ S₂] [Algebra S₁ S₃]

def ringOfDefinitionImage (S₂₀ : Subring S₂) (S₃₀ : Subring S₃) : Subring (S₂
    ⊗[S₁] S₃) :=
  Subring.closure {x | ∃ a ∈ S₂₀, ∃ b ∈ S₃₀, a ⊗ₜ[S₁] b = x}

abbrev Completed (p : ℕ) (S₂₀ : Subring S₂) (S₃₀ : Subring S₃) : Type u :=
  Localization (Submonoid.powers (p : AdicCompletion
    (Ideal.span {(p : ringOfDefinitionImage S₁ S₂₀ S₃₀)}) (ringOfDefinitionImage S₁
        S₂₀ S₃₀)))

abbrev Completed.KernelCompletion {p : ℕ} {S₂₀ : Subring S₂} {S₃₀ : Subring S₃} {R :
    Type u}
    [CommRing R] [Algebra S₁ R] (f : S₂ →ₐ[S₁] R) (g : S₃ →ₐ[S₁] R)
    (μ : Completed S₁ p S₂₀ S₃₀ →+* R)
    (_hμ : ∀ a ∈ S₂₀, ∀ b ∈ S₃₀, ∀ hab : a ⊗ₜ[S₁] b ∈
        ringOfDefinitionImage S₁ S₂₀ S₃₀,
      μ (algebraMap (ringOfDefinitionImage S₁ S₂₀ S₃₀) _ ⟨a ⊗ₜ b, hab⟩) = f a * g
          b) :
    Type u :=
  AdicCompletion (RingHom.ker μ) (Completed S₁ p S₂₀ S₃₀)

end Algebra.TensorProduct

abbrev MvPolynomial.Restricted (A₀ : Type u) [CommRing A₀] (ϖ : A₀) (σ : Type) : Type u :=
  AdicCompletion (Ideal.span {(MvPolynomial.C ϖ : MvPolynomial σ A₀)}) (MvPolynomial σ A₀)

namespace Algebra

variable (A₀ : Type u) [CommRing A₀] (ϖ : A₀)

def IsTopologicallyOfFiniteType (R₀ : Type u) [CommRing R₀] [Algebra A₀ R₀] : Prop :=
  ∃ (m : ℕ) (φ : MvPolynomial.Restricted A₀ ϖ (Fin m) →ₐ[A₀] R₀),
      Function.Surjective φ

def IsTopologicallyOfFiniteTypeTate {R : Type u} [CommRing R] [Algebra A₀ R] (R₀ : Subring R) :
    Prop :=
  ∃ (m : ℕ) (φ : Localization.Away (algebraMap A₀ (MvPolynomial.Restricted A₀ ϖ (Fin m))
      ϖ)
    →ₐ[A₀] R), Function.Surjective φ ∧ ∃ N : ℕ, ∀ x : MvPolynomial.Restricted A₀ ϖ
        (Fin m),
      φ (algebraMap _ _ (algebraMap A₀ _ ϖ ^ N * x)) ∈ R₀

end Algebra

abbrev KaehlerDifferential.ContinuousForms (O A : Type u) [CommRing O] [CommRing A]
    [Algebra O A] (p i : ℕ) : Type u :=
  AdicCompletion (Ideal.span {(p : A)}) (⋀[A]^i Ω[A⁄O])

namespace Derivation

variable {B : Type u} [CommRing B]

def deRhamComplex {D : Type u} [CommRing D] [Algebra B D] {d : ℕ}
    (δ : Fin d → Derivation B D D) (h : ∀ i j, Commute (δ i).toLinearMap (δ j).toLinearMap) :
    CochainComplex (ModuleCat.{u} B) ℕ :=
  CochainComplex.of (fun p => ModuleCat.of B (⋀[B]^p (Fin d → B) ⊗[B] D))
    (fun p => ModuleCat.ofHom (Module.End.koszulDifferential (fun i => (δ i).toLinearMap) p))
    fun p => ModuleCat.hom_ext (Module.End.koszulDifferential_comp_koszulDifferential _ h p)

def deRhamMap {D D' : Type u} [CommRing D] [CommRing D'] [Algebra B D] [Algebra B D']
    {d d' : ℕ} {δ : Fin d → Derivation B D D} {δ' : Fin d' → Derivation B D' D'}
    (h : ∀ i j, Commute (δ i).toLinearMap (δ j).toLinearMap)
    (h' : ∀ i j, Commute (δ' i).toLinearMap (δ' j).toLinearMap) (φ : D →ₐ[B] D')
    (ι : Fin d → Fin d')
    (hι : ∀ v x, δ' v (φ x) = φ (∑ u ∈ Finset.univ.filter (fun u => ι u = v), δ u x)) :
    deRhamComplex δ h ⟶ deRhamComplex δ' h' where
  f p := ModuleCat.ofHom (TensorProduct.map
    (exteriorPower.map p (Fintype.linearCombination B fun u => (Pi.single (ι u) 1 : Fin d' → B)))
      φ.toLinearMap)
  comm' := by
    rintro p _ rfl
    set ιs := Fintype.linearCombination B fun u => (Pi.single (ι u) 1 : Fin d' → B)
    have hcoe : ∀ (n : ℕ) (ω : ⋀[B]^n (Fin d → B)),
        (exteriorPower.map n ιs ω : ExteriorAlgebra B _) =
          ExteriorAlgebra.map ιs (ω : ExteriorAlgebra B _) :=
      fun n => LinearMap.congr_fun (exteriorPower.linearMap_ext (by
        ext m
        simp only [LinearMap.compAlternatingMap_apply, LinearMap.coe_comp, Function.comp_apply,
          exteriorPower.map_apply_ιMulti, Submodule.subtype_apply, exteriorPower.ιMulti_apply_coe,
          AlgHom.toLinearMap_apply, ExteriorAlgebra.map_apply_ιMulti])
        : (Submodule.subtype _).comp (exteriorPower.map n ιs) =
          (ExteriorAlgebra.map ιs).toLinearMap.comp (Submodule.subtype _))
    have he : ∀ u, ιs (Pi.single u 1) = Pi.single (ι u) 1 := fun u => by
      rw [Fintype.linearCombination_apply_single, one_smul]
    have hd : ((deRhamComplex δ h).d p (p + 1)).hom =
        Module.End.koszulDifferential (fun i => (δ i).toLinearMap) p := by
      simp only [deRhamComplex, CochainComplex.of_d, ModuleCat.hom_ofHom]
      rfl
    have hd' : ((deRhamComplex δ' h').d p (p + 1)).hom =
        Module.End.koszulDifferential (fun i => (δ' i).toLinearMap) p := by
      simp only [deRhamComplex, CochainComplex.of_d, ModuleCat.hom_ofHom]
      rfl
    have hx : ∀ x : ⋀[B]^p (Fin d → B) ⊗[B] D, ((deRhamComplex δ h).d p (p + 1)).hom x =
        Module.End.koszulDifferential (fun i => (δ i).toLinearMap) p x :=
      fun x => LinearMap.congr_fun hd x
    have hx' : ∀ x : ⋀[B]^p (Fin d' → B) ⊗[B] D', ((deRhamComplex δ' h').d p (p + 1)).hom x
        =
        Module.End.koszulDifferential (fun i => (δ' i).toLinearMap) p x :=
      fun x => LinearMap.congr_fun hd' x
    apply ModuleCat.hom_ext
    refine TensorProduct.ext' fun ω f => ?_
    show (((deRhamComplex δ' h').d p (p + 1)).hom (TensorProduct.map
        (exteriorPower.map p ιs) φ.toLinearMap (ω ⊗ₜ f)) :
          ⋀[B]^(p + 1) (Fin d' → B) ⊗[B] D') =
      TensorProduct.map (exteriorPower.map (p + 1) ιs)
        φ.toLinearMap (((deRhamComplex δ h).d p (p + 1)).hom (ω ⊗ₜ f))
    rw [hx' _, hx _, TensorProduct.map_tmul, Module.End.koszulDifferential,
      Module.End.koszulDifferential, LinearMap.sum_apply, LinearMap.sum_apply, map_sum]
    simp only [TensorProduct.map_tmul, AlgHom.toLinearMap_apply, Derivation.coeFn_coe, hι,
      map_sum, TensorProduct.tmul_sum]
    rw [← Finset.sum_fiberwise Finset.univ ι]
    refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u hu => ?_
    rw [(Finset.mem_filter.1 hu).2.symm]
    congr 1
    apply Subtype.ext
    rw [LinearMap.restrict_apply, LinearMap.restrict_apply]
    simp only [LinearMap.mulLeft_apply]
    rw [hcoe, hcoe, map_mul, ExteriorAlgebra.map_apply_ι, he]

variable (B) in
structure DeRhamSystem where
  J : Type u
  [preorder : Preorder J]
  [isDirected : IsDirected J (· ≤ ·)]
  [nonempty : Nonempty J]
  ring : J → Type u
  [commRing : ∀ j, CommRing (ring j)]
  [algebra : ∀ j, Algebra B (ring j)]
  rank : J → ℕ
  derivation (j : J) : Fin (rank j) → Derivation B (ring j) (ring j)
  commute (j : J) (a b : Fin (rank j)) :
    Commute (derivation j a).toLinearMap (derivation j b).toLinearMap
  transition {j j' : J} (h : j ≤ j') : ring j →ₐ[B] ring j'
  transition_refl (j : J) : transition (le_refl j) = AlgHom.id B (ring j)
  transition_trans {j j' j'' : J} (h : j ≤ j') (h' : j' ≤ j'') :
    transition (h.trans h') = (transition h').comp (transition h)
  index {j j' : J} (h : j ≤ j') : Fin (rank j) ↪ Fin (rank j')
  index_refl (j : J) : index (le_refl j) = Function.Embedding.refl _
  index_trans {j j' j'' : J} (h : j ≤ j') (h' : j' ≤ j'') :
    index (h.trans h') = (index h).trans (index h')
  derivation_index {j j' : J} (h : j ≤ j') (u : Fin (rank j)) (x : ring j) :
    derivation j' (index h u) (transition h x) = transition h (derivation j u x)
  derivation_eq_zero {j j' : J} (h : j ≤ j') (v : Fin (rank j')) (hv : v ∉ Set.range (index h))
    (x : ring j) : derivation j' v (transition h x) = 0

attribute [instance] DeRhamSystem.preorder DeRhamSystem.isDirected DeRhamSystem.nonempty
  DeRhamSystem.commRing DeRhamSystem.algebra

def DeRhamSystem.diagram (S : DeRhamSystem B) : S.J ⥤ CochainComplex (ModuleCat.{u} B) ℕ where
  obj j := deRhamComplex (S.derivation j) (S.commute j)
  map {j j'} f := deRhamMap (S.commute j) (S.commute j') (S.transition (leOfHom f))
    (S.index (leOfHom f)) fun v x => by
      by_cases hv : v ∈ Set.range (S.index (leOfHom f))
      · obtain ⟨u, rfl⟩ := hv
        have hu : Finset.univ.filter (fun w => S.index (leOfHom f) w = S.index (leOfHom f) u) =
            {u} := by
          ext w
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            EmbeddingLike.apply_eq_iff_eq]
        rw [hu, Finset.sum_singleton, S.derivation_index]
      · rw [Finset.sum_eq_zero fun w hw => absurd ⟨w, (Finset.mem_filter.1 hw).2⟩ hv, map_zero,
          S.derivation_eq_zero _ v hv]
  map_id j := by
    refine HomologicalComplex.hom_ext _ _ fun p => ModuleCat.hom_ext ?_
    change TensorProduct.map (exteriorPower.map p (Fintype.linearCombination B
        fun u => (Pi.single (S.index (le_refl j) u) 1 : Fin (S.rank j) → B)))
      (S.transition (le_refl j)).toLinearMap = LinearMap.id
    have he : (Fintype.linearCombination B fun u => (Pi.single u 1 : Fin (S.rank j) → B)) =
        LinearMap.id := by
      refine LinearMap.pi_ext' fun u => LinearMap.ext_ring ?_
      simp only [LinearMap.comp_apply, LinearMap.single_apply,
        Fintype.linearCombination_apply_single, one_smul, LinearMap.id_apply]
    rw [S.index_refl, S.transition_refl]
    erw [he]
    rw [exteriorPower.map_id, AlgHom.toLinearMap_id, TensorProduct.map_id]
  map_comp {j j' j''} f g := by
    refine HomologicalComplex.hom_ext _ _ fun p => ModuleCat.hom_ext ?_
    change TensorProduct.map (exteriorPower.map p (Fintype.linearCombination B fun u =>
        (Pi.single (S.index ((leOfHom f).trans (leOfHom g)) u) 1 : Fin (S.rank j'') → B)))
      (S.transition ((leOfHom f).trans (leOfHom g))).toLinearMap =
      (TensorProduct.map (exteriorPower.map p (Fintype.linearCombination B fun u =>
          (Pi.single (S.index (leOfHom g) u) 1 : Fin (S.rank j'') → B)))
          (S.transition (leOfHom g)).toLinearMap).comp
        (TensorProduct.map (exteriorPower.map p (Fintype.linearCombination B fun u =>
          (Pi.single (S.index (leOfHom f) u) 1 : Fin (S.rank j') → B)))
          (S.transition (leOfHom f)).toLinearMap)
    have he : ∀ {a b c : ℕ} (i : Fin a ↪ Fin b) (i' : Fin b ↪ Fin c),
        (Fintype.linearCombination B fun u => (Pi.single (i.trans i' u) 1 : Fin c → B)) =
          (Fintype.linearCombination B fun u => (Pi.single (i' u) 1 : Fin c → B)).comp
            (Fintype.linearCombination B fun u => (Pi.single (i u) 1 : Fin b → B)) := by
      intro a b c i i'
      refine LinearMap.pi_ext' fun u => LinearMap.ext_ring ?_
      simp only [LinearMap.comp_apply, LinearMap.single_apply,
        Fintype.linearCombination_apply_single, one_smul, Function.Embedding.trans_apply]
    rw [S.index_trans, S.transition_trans, he, exteriorPower.map_comp, AlgHom.comp_toLinearMap,
      TensorProduct.map_comp]

def DeRhamSystem.crystallineComplex (S : DeRhamSystem B) : CochainComplex (ModuleCat.{u} B) ℕ :=
  colimit S.diagram

structure DeRhamSystem.Hom (S T : DeRhamSystem B) where
  indexMap : S.J →o T.J
  ringHom (j : S.J) : S.ring j →ₐ[B] T.ring (indexMap j)
  index (j : S.J) : Fin (S.rank j) → Fin (T.rank (indexMap j))
  derivation_sum (j : S.J) (v : Fin (T.rank (indexMap j))) (x : S.ring j) :
    T.derivation (indexMap j) v (ringHom j x) =
      ringHom j (∑ u ∈ Finset.univ.filter (fun u => index j u = v), S.derivation j u x)
  ringHom_transition {j j' : S.J} (h : j ≤ j') :
    (ringHom j').comp (S.transition h) = (T.transition (indexMap.monotone h)).comp (ringHom j)
  index_transition {j j' : S.J} (h : j ≤ j') :
    index j' ∘ S.index h = T.index (indexMap.monotone h) ∘ index j

def DeRhamSystem.Hom.crystallineMap {S T : DeRhamSystem B} (g : S.Hom T) :
    S.crystallineComplex ⟶ T.crystallineComplex :=
  colimMap (
    { app j := deRhamMap (S.commute j) (T.commute _) (g.ringHom j) (g.index j)
        (g.derivation_sum j)
      naturality {j j'} f := by
        refine HomologicalComplex.hom_ext _ _ fun p => ModuleCat.hom_ext ?_
        change (TensorProduct.map (exteriorPower.map p (Fintype.linearCombination B fun u =>
            (Pi.single (g.index j' u) 1 : Fin (T.rank (g.indexMap j')) → B)))
            (g.ringHom j').toLinearMap).comp
            (TensorProduct.map (exteriorPower.map p (Fintype.linearCombination B fun u =>
              (Pi.single (S.index (leOfHom f) u) 1 : Fin (S.rank j') → B)))
              (S.transition (leOfHom f)).toLinearMap) =
          (TensorProduct.map (exteriorPower.map p (Fintype.linearCombination B fun u =>
            (Pi.single (T.index (g.indexMap.monotone (leOfHom f)) u) 1 :
              Fin (T.rank (g.indexMap j')) → B)))
            (T.transition (g.indexMap.monotone (leOfHom f))).toLinearMap).comp
            (TensorProduct.map (exteriorPower.map p (Fintype.linearCombination B fun u =>
              (Pi.single (g.index j u) 1 : Fin (T.rank (g.indexMap j)) → B)))
              (g.ringHom j).toLinearMap)
        have he : ∀ {a b c : ℕ} (i : Fin a → Fin b) (i' : Fin b → Fin c),
            (Fintype.linearCombination B fun u => (Pi.single (i' (i u)) 1 : Fin c → B)) =
              (Fintype.linearCombination B fun u => (Pi.single (i' u) 1 : Fin c → B)).comp
                (Fintype.linearCombination B fun u => (Pi.single (i u) 1 : Fin b → B)) := by
          intro a b c i i'
          refine LinearMap.pi_ext' fun u => LinearMap.ext_ring ?_
          simp only [LinearMap.comp_apply, LinearMap.single_apply,
            Fintype.linearCombination_apply_single, one_smul]
        have hi : ∀ u, g.index j' (S.index (leOfHom f) u) =
            T.index (g.indexMap.monotone (leOfHom f)) (g.index j u) :=
          congrFun (g.index_transition (leOfHom f))
        rw [← TensorProduct.map_comp, ← TensorProduct.map_comp, ← exteriorPower.map_comp,
          ← exteriorPower.map_comp, ← he, ← he, ← AlgHom.comp_toLinearMap,
          ← AlgHom.comp_toLinearMap, g.ringHom_transition]
        have hi' : (fun u => (Pi.single (g.index j' (S.index (leOfHom f) u)) 1 :
            Fin (T.rank (g.indexMap j')) → B)) =
            fun u => Pi.single (T.index (g.indexMap.monotone (leOfHom f)) (g.index j u)) 1 :=
          funext fun u => by rw [hi]
        rw [hi'] } :
      S.diagram ⟶ g.indexMap.monotone.functor ⋙ T.diagram) ≫
    colimit.pre T.diagram g.indexMap.monotone.functor

variable (B) in
structure CrystallinePresheaf (𝒰 : Type u) [SmallCategory 𝒰] where
  system : 𝒰 → DeRhamSystem B
  systemHom {U V : 𝒰} (f : V ⟶ U) : (system U).Hom (system V)
  presheaf : CochainComplex (𝒰ᵒᵖ ⥤ ModuleCat.{u} B) ℕ
  evalIso (U : 𝒰) : (((evaluation 𝒰ᵒᵖ (ModuleCat.{u} B)).obj (Opposite.op
      U)).mapHomologicalComplex
    (ComplexShape.up ℕ)).obj presheaf ≅ (system U).crystallineComplex
  evalIso_naturality {U V : 𝒰} (f : V ⟶ U) :
    (NatTrans.mapHomologicalComplex ((evaluation 𝒰ᵒᵖ (ModuleCat.{u} B)).map f.op)
      (ComplexShape.up ℕ)).app presheaf ≫ (evalIso V).hom =
      (evalIso U).hom ≫ (systemHom f).crystallineMap

def CrystallinePresheaf.hypercohomology {𝒰 : Type u} [SmallCategory 𝒰]
    (J : GrothendieckTopology 𝒰) [HasSheafify J (ModuleCat.{u} B)]
    [HasDerivedCategory (Sheaf J (ModuleCat.{u} B))] [HasDerivedCategory (ModuleCat.{u} B)]
    [EnoughInjectives (Sheaf J (ModuleCat.{u} B))]
    [(sheafToPresheaf J (ModuleCat.{u} B) ⋙ (lim : (𝒰ᵒᵖ ⥤ ModuleCat.{u} B) ⥤
        _)).Additive]
    (F : CrystallinePresheaf B 𝒰) : DerivedCategory.Plus (ModuleCat.{u} B) :=
  (sheafToPresheaf J (ModuleCat.{u} B) ⋙ lim).rightDerivedFunctorPlus.obj
    (DerivedCategory.Plus.Q.obj ⟨(((presheafToSheaf J (ModuleCat.{u} B)).mapHomologicalComplex
      (ComplexShape.up ℕ)).obj F.presheaf).extend ComplexShape.embeddingUpNat, 0,
          inferInstance⟩)

end Derivation
