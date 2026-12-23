import Canon.Lemmas.ClassicalLanglands.PerfectComplex.QuasiIso
import Mathlib.Algebra.Homology.Augment
import Mathlib.LinearAlgebra.TensorProduct.Prod
import Mathlib.RingTheory.Flat.Equalizer
import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.RingTheory.Finiteness.Cardinality
import Mathlib.RingTheory.Noetherian.Basic

/-!
# Finite projective models of flat complexes

Over a Noetherian ring, a complex of flat modules that is concentrated in the degrees `0, …, n`
and has finitely generated homology receives a quasi-isomorphism from a complex of finitely
generated projective modules concentrated in the same degrees (the lemma of Mumford's
*Abelian varieties*, II §5). Chain complexes indexed by `ℕ` are used: their degree `i` is the
cohomological degree `n - i`, so that the induction removes the degree `0`.
-/

universe v u

open CategoryTheory Limits

namespace Module.Flat

variable {R : Type u} [CommRing R]

/-- The kernel of a surjection between flat modules is flat. -/
theorem ker_of_surjective {N : Type v} {P : Type*} [AddCommGroup N] [Module R N]
    [AddCommGroup P] [Module R P] [Module.Flat R N] [Module.Flat R P] (f : N →ₗ[R] P)
    (hf : Function.Surjective f) : Module.Flat R (LinearMap.ker f) := by
  rw [Module.Flat.iff_rTensor_injective']
  intro I
  have hp := fun (A : Type u) (_ : AddCommGroup A) (_ : Module R A) =>
    LinearMap.lTensor_injective_of_exact_of_flat f hf (LinearMap.ker f).subtype
      (LinearMap.ker f).injective_subtype (LinearMap.exact_subtype_ker_map f) A
  have hc : LinearMap.rTensor N (Submodule.subtype I) ∘ₗ
        (LinearMap.ker f).subtype.lTensor I =
      (LinearMap.ker f).subtype.lTensor R ∘ₗ
        LinearMap.rTensor (LinearMap.ker f) (Submodule.subtype I) := by
    rw [LinearMap.rTensor_comp_lTensor, LinearMap.lTensor_comp_rTensor]
  have hi : Function.Injective (LinearMap.rTensor N (Submodule.subtype I) ∘ₗ
      (LinearMap.ker f).subtype.lTensor I) :=
    (Module.Flat.rTensor_preserves_injective_linearMap _ (Submodule.injective_subtype I)).comp
      (hp I inferInstance inferInstance)
  rw [hc] at hi
  exact Function.Injective.of_comp hi

/-- The product of two flat modules is flat. -/
theorem prod_of_flat {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [Module.Flat R M] [Module.Flat R N] : Module.Flat R (M × N) := by
  rw [Module.Flat.iff_rTensor_injective']
  intro I
  have hc : (TensorProduct.prodRight R R R M N).toLinearMap ∘ₗ
        LinearMap.rTensor (M × N) (Submodule.subtype I) =
      (LinearMap.rTensor M (Submodule.subtype I)).prodMap
          (LinearMap.rTensor N (Submodule.subtype I)) ∘ₗ
        (TensorProduct.prodRight R R I M N).toLinearMap := by
    ext <;> simp
  have h := ((Module.Flat.rTensor_preserves_injective_linearMap (M := M) _
    (Submodule.injective_subtype I)).prodMap
      (Module.Flat.rTensor_preserves_injective_linearMap (M := N) _
        (Submodule.injective_subtype I))).comp (TensorProduct.prodRight R R I M N).injective
  refine Function.Injective.of_comp (f := TensorProduct.prodRight R R R M N) ?_
  convert h using 1
  exact congrArg DFunLike.coe hc

end Module.Flat

namespace ChainComplex

variable {A : Type u} [CommRing A]

/-- The induction on the length behind `exists_finite_projective_quasiIso`, with finite generation
of the homology stated by generators. -/
theorem exists_finite_projective_model [IsNoetherianRing A] (n : ℕ)
    (C : ChainComplex (ModuleCat.{u} A) ℕ) (hC : ∀ i, n < i → IsZero (C.X i))
    (hflat : ∀ i, Module.Flat A (C.X i))
    (hfg : ∀ i, ∃ N : Submodule A (C.X i), N.FG ∧ N ≤ LinearMap.ker (C.d i (i - 1)).hom ∧
      LinearMap.ker (C.d i (i - 1)).hom ≤ N ⊔ LinearMap.range (C.d (i + 1) i).hom) :
    ∃ (K : ChainComplex (ModuleCat.{u} A) ℕ) (φ : K ⟶ C),
      (∀ i, Module.Finite A (K.X i) ∧ Module.Projective A (K.X i)) ∧
        (∀ i, n < i → IsZero (K.X i)) ∧ QuasiIso φ := by
  induction n generalizing C with
  | zero =>
    refine ⟨C, 𝟙 C, fun i => ?_, hC, inferInstance⟩
    cases i with
    | zero =>
      obtain ⟨N, hN, -, hle⟩ := hfg 0
      have h₁ : C.d 1 0 = 0 := (hC 1 one_pos).eq_of_src _ _
      have h₀ : C.d 0 (0 - 1) = 0 := C.shape _ _ (by simp)
      have : Module.Finite A (C.X 0) := by
        refine ⟨?_⟩
        simp [h₁] at hle
        rwa [← hle]
      have := hflat 0
      have : Module.FinitePresentation A (C.X 0) := Module.finitePresentation_of_finite A _
      exact ⟨inferInstance, Module.Flat.projective_of_finitePresentation⟩
    | succ i =>
      have := ModuleCat.subsingleton_of_isZero (hC (i + 1) i.succ_pos)
      exact ⟨inferInstance, inferInstance⟩
  | succ n ih =>
    obtain ⟨N₀, hN₀, -, hle₀⟩ := hfg 0
    obtain ⟨m, g₀, hg₀⟩ := (Submodule.fg_iff_exists_fin_linearMap A _).mp hN₀
    have htop : ∀ z : C.X 0, ∃ f e, z = g₀ f + C.d 1 0 e := by
      intro z
      have hz : z ∈ N₀ ⊔ LinearMap.range (C.d 1 0).hom :=
        hle₀ (by simp)
      obtain ⟨a, ha, b, ⟨e, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hz
      rw [← hg₀] at ha
      obtain ⟨f, rfl⟩ := ha
      exact ⟨f, e, rfl⟩
    let P : C.X 1 × (Fin m → A) →ₗ[A] C.X 0 := (C.d 1 0).hom.coprod g₀
    have hP : Function.Surjective P := fun z => by
      obtain ⟨f, e, rfl⟩ := htop z
      exact ⟨(e, f), by simp [P, add_comm]⟩
    have hdd : ∀ (x : C.X 2), C.d 1 0 (C.d 2 1 x) = 0 := fun x =>
      ConcreteCategory.congr_hom (C.d_comp_d 2 1 0) x
    have hd00 : ∀ (L : ChainComplex (ModuleCat.{u} A) ℕ) (x : L.X 0), L.d 0 0 x = 0 := fun L x =>
      ConcreteCategory.congr_hom (L.shape 0 0 (by simp)) x
    let j : C.X 2 →ₗ[A] LinearMap.ker P :=
      LinearMap.codRestrict _ (LinearMap.inl A _ _ ∘ₗ (C.d 2 1).hom)
        fun x => by simp [P, hdd x]
    have hw : (truncate.obj (truncate.obj C)).d 1 0 ≫
        ModuleCat.ofHom j = 0 := by
      refine ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext ?_)
      exact Prod.ext (ConcreteCategory.congr_hom (C.d_comp_d 3 2 1) x) rfl
    let C' : ChainComplex (ModuleCat.{u} A) ℕ :=
      augment (truncate.obj (truncate.obj C))
        (X := ModuleCat.of A (LinearMap.ker P)) (ModuleCat.ofHom j) hw
    have hC'd : ∀ e : C.X 2, C'.d 1 0 e = j e := fun _ => rfl
    have hj : ∀ e : C.X 2, (j e).1 = (C.d 2 1 e, 0) := fun _ => rfl
    have hC' : ∀ i, n < i → IsZero (C'.X i) := fun i hi => by
      obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
      exact hC (i + 2) (by omega)
    have hflat' : ∀ i, Module.Flat A (C'.X i) := fun i => by
      cases i with
      | zero =>
        have := hflat 0
        have := hflat 1
        have : Module.Flat A (C.X 1 × (Fin m → A)) := Module.Flat.prod_of_flat
        exact Module.Flat.ker_of_surjective P hP
      | succ i => exact hflat (i + 2)
    have hfg' : ∀ i, ∃ N : Submodule A (C'.X i), N.FG ∧
        N ≤ LinearMap.ker (C'.d i (i - 1)).hom ∧
          LinearMap.ker (C'.d i (i - 1)).hom ≤ N ⊔ LinearMap.range (C'.d (i + 1) i).hom := by
      rintro (_ | _ | i)
      · obtain ⟨N₁, hN₁, hN₁k, hle₁⟩ := hfg 1
        let q : LinearMap.ker P →ₗ[A] (Fin m → A) :=
          LinearMap.snd A _ _ ∘ₗ Submodule.subtype _
        obtain ⟨s, hs⟩ := (IsNoetherian.noetherian (LinearMap.range q) :
          (LinearMap.range q).FG)
        have hsmem : ∀ y ∈ s, y ∈ LinearMap.range q := fun y hy =>
          hs ▸ Submodule.subset_span hy
        choose t ht using hsmem
        let ι₁ : N₁ →ₗ[A] LinearMap.ker P :=
          LinearMap.codRestrict _ (LinearMap.inl A _ _ ∘ₗ N₁.subtype)
            fun x => by
              have : C.d 1 0 x.1 = 0 := hN₁k x.2
              simp [P, this]
        let M : Submodule A (LinearMap.ker P) :=
          Submodule.span A (Set.range fun y : s => t y.1 y.2)
        refine ⟨M ⊔ LinearMap.range ι₁, ?_, ?_, fun z _ => ?_⟩
        · have : Module.Finite A N₁ := Module.Finite.iff_fg.mpr hN₁
          exact (Submodule.fg_span (Set.finite_range _)).sup
            (Module.Finite.iff_fg.mp (Module.Finite.range ι₁))
        · simp
        · change LinearMap.ker P at z
          have hM : M.map q = LinearMap.range q := by
            rw [Submodule.map_span, ← Set.range_comp, ← hs]
            congr 1
            ext y
            simp only [Set.mem_range, Function.comp_apply, ht, Subtype.exists,
              Finset.mem_coe, exists_prop, exists_eq_right]
          obtain ⟨a, ha, haz⟩ : q z ∈ M.map q := hM ▸ LinearMap.mem_range_self q z
          have hsnd : (z - a).1.2 = 0 := by simpa [q, sub_eq_zero] using haz.symm
          have hc : C.d 1 0 (z - a).1.1 = 0 := by
            have : (C.d 1 0).hom (z - a).1.1 + g₀ (z - a).1.2 = 0 := (z - a).2
            rwa [hsnd, map_zero, add_zero] at this
          obtain ⟨b, hb, c, ⟨e, rfl⟩, hbc⟩ := Submodule.mem_sup.mp (hle₁ hc)
          have hzab : z = (a + ι₁ ⟨b, hb⟩) + j e := by
            rw [add_assoc, eq_comm, ← eq_sub_iff_add_eq']
            exact Subtype.ext (Prod.ext hbc ((add_zero 0).trans hsnd.symm))
          change (z : LinearMap.ker P) ∈ (M ⊔ LinearMap.range ι₁) ⊔ LinearMap.range j
          rw [hzab]
          exact Submodule.add_mem_sup
            (Submodule.add_mem_sup ha (LinearMap.mem_range_self ι₁ _))
            (LinearMap.mem_range_self j e)
      · obtain ⟨N₂, hN₂, hN₂k, hle₂⟩ := hfg 2
        have hker : LinearMap.ker (C'.d 1 0).hom = LinearMap.ker (C.d 2 1).hom := by
          ext x
          exact ⟨fun h => congrArg (fun y : LinearMap.ker P => y.1.1) h,
            fun h => Subtype.ext (Prod.ext h rfl)⟩
        exact ⟨N₂, hN₂, hker ▸ hN₂k, hker ▸ hle₂⟩
      · exact hfg (i + 3)
    obtain ⟨K', ψ, hK', hK'0, hψ⟩ := ih C' hC' hflat' hfg'
    let toKer : K'.X 0 ⟶ ModuleCat.of A (LinearMap.ker P) := ψ.f 0
    let fK : K'.X 0 ⟶ ModuleCat.of A (Fin m → A) :=
      ModuleCat.ofHom (-(LinearMap.snd A _ _ ∘ₗ Submodule.subtype _ ∘ₗ toKer.hom))
    have hψd : ∀ x, toKer (K'.d 1 0 x) = j (ψ.f 1 x) := fun x =>
      (ConcreteCategory.congr_hom (ψ.comm 1 0) x).symm
    have hwK : K'.d 1 0 ≫ fK = 0 :=
      ModuleCat.hom_ext (LinearMap.ext fun x =>
        (congrArg (fun y : LinearMap.ker P => -y.1.2) (hψd x)).trans neg_zero)
    let fC : K'.X 0 ⟶ C.X 1 :=
      ModuleCat.ofHom (LinearMap.fst A _ _ ∘ₗ Submodule.subtype _ ∘ₗ toKer.hom)
    let K : ChainComplex (ModuleCat.{u} A) ℕ := augment K' fK hwK
    let φf : ∀ i, K.X i ⟶ C.X i
      | 0 => ModuleCat.ofHom g₀
      | 1 => fC
      | i + 2 => ψ.f (i + 1)
    let φ : K ⟶ C :=
      { f := φf
        comm' := by
          rintro i k rfl
          match k with
          | 0 =>
            refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
            have hx : (C.d 1 0).hom (toKer x).1.1 + g₀ (toKer x).1.2 = 0 := (toKer x).2
            change (C.d 1 0).hom (toKer x).1.1 = g₀ (-(toKer x).1.2)
            rw [map_neg]
            exact eq_neg_of_add_eq_zero_left hx
          | 1 =>
            refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
            exact (congrArg (fun y : LinearMap.ker P => y.1.1) (hψd x)).symm
          | k + 2 => exact ψ.comm (k + 2) (k + 1) }
    have hKd : ∀ x : K'.X 0, K.d 1 0 x = -(toKer x).1.2 := fun _ => rfl
    have hφ₁ : ∀ x : K'.X 0, φ.f 1 x = (toKer x).1.1 := fun _ => rfl
    refine ⟨K, φ, fun i => ?_, fun i hi => ?_, ?_⟩
    · cases i with
      | zero => exact ⟨inferInstanceAs (Module.Finite A (Fin m → A)),
          inferInstanceAs (Module.Projective A (Fin m → A))⟩
      | succ i => exact hK' i
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
      exact hK'0 i (by omega)
    · refine (quasiIso_iff φ).mpr fun i => ?_
      match i with
      | 0 =>
        rw [HomologicalComplex.moduleCat_quasiIsoAt_iff φ 1 0 0 (by simp) (by simp)]
        obtain ⟨hsur, -⟩ :=
          (HomologicalComplex.moduleCat_quasiIsoAt_iff ψ 1 0 0 (by simp) (by simp)).mp
            (hψ.quasiIsoAt 0)
        constructor
        · intro z _
          obtain ⟨f, e, rfl⟩ := htop z
          exact ⟨f, e, hd00 K f, rfl⟩
        · intro f w _ hf
          let z' : LinearMap.ker P :=
            ⟨(-w, f), by
              change g₀ f = _ at hf
              simp [P, hf]⟩
          obtain ⟨x, e, -, hz⟩ := hsur z' (hd00 C' z')
          refine ⟨(-x : K'.X 0), ?_⟩
          have h2 : (f : Fin m → A) = (toKer x).1.2 + (0 : Fin m → A) :=
            congrArg (fun y : LinearMap.ker P => y.1.2) hz
          refine (h2.trans (add_zero _)).trans ?_
          refine Eq.trans ?_ (hKd (-x)).symm
          rw [map_neg]
          exact (neg_neg _).symm
      | 1 =>
        rw [HomologicalComplex.moduleCat_quasiIsoAt_iff φ 2 1 0 (by simp) (by simp)]
        obtain ⟨hsur, hinj⟩ :=
          (HomologicalComplex.moduleCat_quasiIsoAt_iff ψ 1 0 0 (by simp) (by simp)).mp
            (hψ.quasiIsoAt 0)
        constructor
        · intro c hc
          let z' : LinearMap.ker P := ⟨(c, 0), by simpa [P] using hc⟩
          obtain ⟨x, e, -, hz⟩ := hsur z' (hd00 C' z')
          have h1 : c = (toKer x).1.1 + C.d 2 1 e :=
            congrArg (fun y : LinearMap.ker P => y.1.1) hz
          have h2 : 0 = (toKer x).1.2 + 0 := congrArg (fun y : LinearMap.ker P => y.1.2) hz
          refine ⟨x, e, ?_, (hφ₁ x).symm ▸ h1⟩
          rw [hKd, ← add_zero (toKer x).1.2, ← h2, neg_zero]
          rfl
        · intro x e hx he
          refine hinj x e (hd00 K' x) ?_
          exact Subtype.ext (Prod.ext he (neg_eq_zero.mp hx))
      | 2 =>
        rw [HomologicalComplex.moduleCat_quasiIsoAt_iff φ 3 2 1 (by simp) (by simp)]
        obtain ⟨hsur, hinj⟩ :=
          (HomologicalComplex.moduleCat_quasiIsoAt_iff ψ 2 1 0 (by simp) (by simp)).mp
            (hψ.quasiIsoAt 1)
        constructor
        · intro z hz
          exact hsur z (Subtype.ext (Prod.ext hz rfl))
        · intro x e hx he
          exact hinj x e hx he
      | i + 3 =>
        rw [HomologicalComplex.moduleCat_quasiIsoAt_iff φ (i + 4) (i + 3) (i + 2)
          (by simp) (by simp)]
        exact (HomologicalComplex.moduleCat_quasiIsoAt_iff ψ (i + 3) (i + 2) (i + 1)
          (by simp) (by simp)).mp (hψ.quasiIsoAt (i + 2))

/-- Over a Noetherian ring, a chain complex of flat modules concentrated in the degrees
`0, …, n` with finitely generated homology receives a quasi-isomorphism from a complex of
finitely generated projective modules concentrated in the same degrees. -/
theorem exists_finite_projective_quasiIso [IsNoetherianRing A] (n : ℕ)
    (C : ChainComplex (ModuleCat.{u} A) ℕ) (hC : ∀ i, n < i → IsZero (C.X i))
    (hflat : ∀ i, Module.Flat A (C.X i)) (hfin : ∀ i, Module.Finite A (C.homology i)) :
    ∃ (K : ChainComplex (ModuleCat.{u} A) ℕ) (φ : K ⟶ C),
      (∀ i, Module.Finite A (K.X i) ∧ Module.Projective A (K.X i)) ∧
        (∀ i, n < i → IsZero (K.X i)) ∧ QuasiIso φ :=
  exists_finite_projective_model n C hC hflat fun i =>
    C.exists_fg_cycles_le (by simp) (by cases i <;> simp) (hfin i)

end ChainComplex
