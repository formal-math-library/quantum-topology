/-
The homology of an endomorphism: block decompositions and reduction of integral complexes.
-/
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.FreeModule.PID

/-!
# The homology of an endomorphism

The homology of an endomorphism `δ` is its cycles modulo the boundaries that are cycles.  A
splitting of `δ` into blocks splits the homology.  A free complex of finite rank over the
integers that has no homology has none after reduction modulo two, since it is contractible.

## Main results

* `FarFloer.nonempty_equiv_directSum_cyclesModBoundaries`: a block decomposition.
* `FarFloer.nonempty_equiv_directSum_of_fibres`: the blocks are the fibres of a function.
* `FarFloer.exists_contraction`: an acyclic free complex over a principal ideal domain contracts.
* `FarFloer.subsingleton_cyclesModBoundaries_modTwo`: reduction modulo two.
-/

open DirectSum

noncomputable section

namespace FarFloer

variable {R : Type*} [CommRing R] {V W : Type*} [AddCommGroup V] [Module R V]
  [AddCommGroup W] [Module R W]

/-- The cycles of an endomorphism modulo those of its boundaries that are cycles. -/
abbrev CyclesModBoundaries (δ : V →ₗ[R] V) : Type _ :=
  ↥(LinearMap.ker δ) ⧸ (LinearMap.range δ).submoduleOf (LinearMap.ker δ)

/-- The map on homology of a map that commutes with the endomorphisms. -/
def cyclesMap {δ : V →ₗ[R] V} {ε : W →ₗ[R] W} (f : V →ₗ[R] W) (hf : ∀ v, f (δ v) = ε (f v)) :
    CyclesModBoundaries δ →ₗ[R] CyclesModBoundaries ε :=
  Submodule.mapQ _ _
    (f.restrict (p := LinearMap.ker δ) (q := LinearMap.ker ε) fun v hv => by
      rw [LinearMap.mem_ker] at hv ⊢
      rw [← hf, hv, map_zero])
    fun v hv => by
      obtain ⟨w, hw⟩ := hv
      exact ⟨f w, (hf w).symm.trans (congrArg f hw)⟩

/-- The map on homology sends the class of a cycle to the class of its image. -/
theorem cyclesMap_mk {δ : V →ₗ[R] V} {ε : W →ₗ[R] W} (f : V →ₗ[R] W)
    (hf : ∀ v, f (δ v) = ε (f v)) (v : ↥(LinearMap.ker δ)) :
    cyclesMap f hf (Submodule.Quotient.mk v) = Submodule.Quotient.mk
      ⟨f v, by rw [LinearMap.mem_ker, ← hf, LinearMap.mem_ker.1 v.2, map_zero]⟩ :=
  rfl

/-- **The homology of a complex made of blocks is the sum of their homologies.**  The blocks are
given by inclusions and projections that are chain maps; only those in `σ` are not zero. -/
theorem nonempty_equiv_directSum_cyclesModBoundaries {ι : Type*} {B : ι → Type*}
    [∀ s, AddCommGroup (B s)] [∀ s, Module R (B s)] (δ : V →ₗ[R] V)
    (ε : ∀ s, B s →ₗ[R] B s) (i : ∀ s, B s →ₗ[R] V) (p : ∀ s, V →ₗ[R] B s) (σ : Finset ι)
    (hi : ∀ s b, i s (ε s b) = δ (i s b)) (hp : ∀ s v, p s (δ v) = ε s (p s v))
    (hpi : ∀ s b, p s (i s b) = b) (hne : ∀ s t b, t ≠ s → p t (i s b) = 0)
    (hsum : ∀ v, ∑ s ∈ σ, i s (p s v) = v) :
    Nonempty (CyclesModBoundaries δ ≃ₗ[R] ⨁ s, CyclesModBoundaries (ε s)) := by
  classical
  let f := fun s => cyclesMap (i s) (hi s)
  let g := fun s => cyclesMap (p s) (hp s)
  have hgf : ∀ s a, g s (f s a) = a := fun s a => by
    obtain ⟨⟨a, ha⟩, rfl⟩ := Submodule.mkQ_surjective _ a
    exact congrArg Submodule.Quotient.mk (Subtype.ext (hpi s a))
  have hgf' : ∀ s t a, t ≠ s → g t (f s a) = 0 := fun s t a hts => by
    obtain ⟨⟨a, ha⟩, rfl⟩ := Submodule.mkQ_surjective _ a
    exact (congrArg Submodule.Quotient.mk (Subtype.ext (hne s t a hts))).trans
      (Submodule.Quotient.mk_zero _)
  have hfg : ∀ v, ∑ s ∈ σ, f s (g s v) = v := fun v => by
    obtain ⟨⟨v, hv⟩, rfl⟩ := Submodule.mkQ_surjective _ v
    let w : ι → ↥(LinearMap.ker δ) := fun s => ⟨i s (p s v), by
      rw [LinearMap.mem_ker, ← hi, ← hp, LinearMap.mem_ker.1 hv, map_zero, map_zero]⟩
    change ∑ s ∈ σ, Submodule.mkQ _ (w s) = _
    rw [← map_sum]
    exact congrArg _ (Subtype.ext ((Submodule.coe_sum _ _ _).trans (hsum v)))
  have hout : ∀ s ∉ σ, ∀ a, a = (0 : CyclesModBoundaries (ε s)) := fun s hs a => by
    rw [← hgf s a, ← hfg (f s a), map_sum]
    refine Finset.sum_eq_zero fun t ht => ?_
    rw [hgf' s t a fun h => hs (h ▸ ht), map_zero, map_zero]
  let F : (⨁ s, CyclesModBoundaries (ε s)) →ₗ[R] CyclesModBoundaries δ :=
    DirectSum.toModule R ι _ f
  let G : CyclesModBoundaries δ →ₗ[R] ⨁ s, CyclesModBoundaries (ε s) :=
    ∑ s ∈ σ, (DirectSum.lof R ι _ s).comp (g s)
  refine ⟨LinearEquiv.ofLinearMap G F (DirectSum.linearMap_ext R fun s => ?_) ?_⟩
  · ext a : 1
    simp only [LinearMap.comp_apply, LinearMap.id_comp, F, G, DirectSum.toModule_lof,
      LinearMap.sum_apply]
    by_cases hs : s ∈ σ
    · rw [Finset.sum_eq_single_of_mem s hs fun t _ hts => by rw [hgf' s t a hts, map_zero], hgf]
    · rw [hout s hs a, map_zero]
      simp
  · refine LinearMap.ext fun v => ?_
    simpa [F, G, DirectSum.toModule_lof] using hfg v

/-- The coefficient of a basis vector in a finite row. -/
theorem finsum_single_apply {κ : Type*} [Fintype κ] (f : κ → R) (z : κ) :
    (∑ᶠ y, Finsupp.single y (f y)) z = f z := by
  classical
  simp [finsum_eq_sum_of_fintype, Finsupp.finsetSum_apply, Finsupp.single_apply]

/-- **A complex without matrix coefficients between different fibres of a function on its basis
splits along the fibres.** -/
theorem nonempty_equiv_directSum_of_fibres {G ι : Type*} [Finite G] (c : G → ι)
    (n : G → G → R) (H : ι → Type*) (e : ∀ s, H s ≃ {x // c x = s})
    (hn : ∀ x y, c x ≠ c y → n x y = 0) :
    Nonempty (CyclesModBoundaries
        (Finsupp.linearCombination R fun x => ∑ᶠ y, Finsupp.single y (n x y)) ≃ₗ[R]
      ⨁ s, CyclesModBoundaries (Finsupp.linearCombination R fun x : H s =>
        ∑ᶠ y, Finsupp.single y (n (e s x) (e s y)))) := by
  classical
  have : Fintype G := Fintype.ofFinite G
  have hfin : ∀ s, Fintype (H s) := fun s => Fintype.ofEquiv _ (e s).symm
  have hinj : ∀ s, Function.Injective fun x : H s => (e s x : G) :=
    fun s => Subtype.val_injective.comp (e s).injective
  have hrange : ∀ s y, c y = s ↔ ∃ x : H s, (e s x : G) = y := fun s y =>
    ⟨fun h => ⟨(e s).symm ⟨y, h⟩, by simp⟩, fun ⟨x, hx⟩ => hx ▸ (e s x).2⟩
  refine nonempty_equiv_directSum_cyclesModBoundaries _ _
    (fun s => Finsupp.lmapDomain R R fun x : H s => (e s x : G))
    (fun s => Finsupp.lcomapDomain (fun x : H s => (e s x : G)) (hinj s))
    (Finset.univ.image c) (fun s => ?_) (fun s => ?_)
    (fun s b => Finsupp.comapDomain_mapDomain _ (hinj s) b) (fun s t b hts => ?_) fun v => ?_
  · intro v
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add v w hv hw => simp only [map_add, hv, hw]
    | single x a => ?_
    ext z
    simp only [Finsupp.linearCombination_single, map_smul,
      Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, Finsupp.smul_apply]
    congr 1
    rw [finsum_single_apply]
    by_cases hz : c z = s
    · obtain ⟨w, rfl⟩ := (hrange s z).1 hz
      rw [Finsupp.mapDomain_apply (hinj s), finsum_single_apply]
    · rw [Finsupp.mapDomain_of_notMem_range _ _ fun ⟨w, hw⟩ => hz ((hrange s z).2 ⟨w, hw⟩),
        hn _ _ fun h => hz (h.symm.trans (e s x).2)]
  · intro v
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add v w hv hw => simp only [map_add, hv, hw]
    | single x a => ?_
    ext z
    simp only [Finsupp.linearCombination_single, map_smul, Finsupp.smul_apply]
    change a • (∑ᶠ y, Finsupp.single y (n x y)) (e s z : G) = _
    rw [finsum_single_apply]
    by_cases hx : c x = s
    · obtain ⟨w, rfl⟩ := (hrange s x).1 hx
      have : Finsupp.comapDomain (fun x : H s => (e s x : G))
          (Finsupp.single (e s w : G) a) (hinj s).injOn = Finsupp.single w a :=
        Finsupp.comapDomain_single _ _ _ _
      change _ = Finsupp.linearCombination R
        (fun x : H s => ∑ᶠ y, Finsupp.single y (n (e s x) (e s y)))
        (Finsupp.comapDomain (fun x : H s => (e s x : G)) (Finsupp.single _ a) (hinj s).injOn) z
      rw [this, Finsupp.linearCombination_single, Finsupp.smul_apply, finsum_single_apply]
    · have : Finsupp.comapDomain (fun x : H s => (e s x : G)) (Finsupp.single x a)
          (hinj s).injOn = 0 := Finsupp.ext fun w => by
        simp [show x ≠ (e s w : G) from fun h => hx ((hrange s x).2 ⟨w, h.symm⟩)]
      change _ = Finsupp.linearCombination R
        (fun x : H s => ∑ᶠ y, Finsupp.single y (n (e s x) (e s y)))
        (Finsupp.comapDomain (fun x : H s => (e s x : G)) (Finsupp.single _ a) (hinj s).injOn) z
      rw [this, map_zero, hn _ _ fun h => hx (h.trans (e s z).2)]
      simp
  · refine Finsupp.ext fun w => ?_
    change Finsupp.mapDomain (fun x : H s => (e s x : G)) b (e t w : G) = _
    rw [Finsupp.mapDomain_of_notMem_range _ _ fun ⟨x, hx⟩ =>
      hts ((e t w).2.symm.trans ((congrArg c hx).symm.trans (e s x).2))]
    rfl
  · refine Finsupp.ext fun z => ?_
    simp only [Finsupp.finsetSum_apply, Finsupp.lmapDomain_apply]
    obtain ⟨w, hw⟩ := (hrange (c z) z).1 rfl
    rw [Finset.sum_eq_single_of_mem (c z) (by simp) fun s _ hs =>
      Finsupp.mapDomain_of_notMem_range _ _ fun ⟨x, hx⟩ => hs ((hrange s z).2 ⟨x, hx⟩).symm]
    refine (congrArg _ hw.symm).trans ((Finsupp.mapDomain_apply (hinj (c z)) _ _).trans ?_)
    exact congrArg v hw

/-- **An acyclic free complex of finite rank over a principal ideal domain contracts.** -/
theorem exists_contraction [IsDomain R] [IsPrincipalIdealRing R] [Module.Free R V]
    [Module.Finite R V] (δ : V →ₗ[R] V) (hd : ∀ v, δ (δ v) = 0)
    (h : Subsingleton (CyclesModBoundaries δ)) :
    ∃ κ : V →ₗ[R] V, ∀ v, δ (κ v) + κ (δ v) = v := by
  have hK : ∀ v ∈ LinearMap.ker δ, v ∈ LinearMap.range δ := fun v hv => by
    have := (Submodule.Quotient.mk_eq_zero ((LinearMap.range δ).submoduleOf (LinearMap.ker δ))
      (x := ⟨v, hv⟩)).1 (Subsingleton.elim _ _)
    exact this
  have : Module.Projective R ↥(LinearMap.ker δ) := Module.Projective.of_free
  obtain ⟨s, hs⟩ := Module.projective_lifting_property
    (δ.codRestrict (LinearMap.ker δ) fun v => LinearMap.mem_ker.2 (hd v)) LinearMap.id
    fun ⟨v, hv⟩ => (hK v hv).imp fun w hw => Subtype.ext hw
  let b := δ.codRestrict (LinearMap.ker δ) fun v => LinearMap.mem_ker.2 (hd v)
  have hb : ∀ u, b (s u) = u := fun u => LinearMap.congr_fun hs u
  have hbv : ∀ u : ↥(LinearMap.ker δ), δ (s u) = u := fun u => congrArg Subtype.val (hb u)
  let r : V →ₗ[R] ↥(LinearMap.ker δ) := (LinearMap.id - s ∘ₗ b).codRestrict _ fun v => by
    rw [LinearMap.mem_ker, LinearMap.sub_apply, map_sub, LinearMap.comp_apply, hbv]
    exact sub_self (δ v)
  refine ⟨s ∘ₗ r, fun v => ?_⟩
  have h₂ : r (δ v) = b v := Subtype.ext <| by
    change δ v - s (b (δ v)) = δ v
    rw [show b (δ v) = 0 from Subtype.ext (hd v), map_zero, sub_zero]
  simp only [LinearMap.comp_apply, hbv, h₂]
  exact sub_add_cancel v (s (b v))

/-- **An acyclic integral complex stays acyclic modulo two.** -/
theorem subsingleton_cyclesModBoundaries_modTwo {G : Type*} [Finite G] (n : G → G → ℤ)
    (m : G → G → ZMod 2) (hm : ∀ x y, (n x y : ZMod 2) = m x y)
    (hd : ∀ v, Finsupp.linearCombination ℤ (fun x => ∑ᶠ y, Finsupp.single y (n x y))
      (Finsupp.linearCombination ℤ (fun x => ∑ᶠ y, Finsupp.single y (n x y)) v) = 0)
    (h : Subsingleton (CyclesModBoundaries
      (Finsupp.linearCombination ℤ fun x => ∑ᶠ y, Finsupp.single y (n x y)))) :
    Subsingleton (CyclesModBoundaries
      (Finsupp.linearCombination (ZMod 2) fun x => ∑ᶠ y, Finsupp.single y (m x y))) := by
  classical
  have : Fintype G := Fintype.ofFinite G
  obtain ⟨κ, hκ⟩ := exists_contraction _ hd h
  set δ := Finsupp.linearCombination ℤ fun x => ∑ᶠ y, Finsupp.single y (n x y)
  set ε := Finsupp.linearCombination (ZMod 2) fun x => ∑ᶠ y, Finsupp.single y (m x y)
  let r : (G →₀ ℤ) →+ (G →₀ ZMod 2) :=
    Finsupp.mapRange.addMonoidHom (Int.castAddHom (ZMod 2))
  have hr : ∀ (a : ℤ) v, r (a • v) = (a : ZMod 2) • r v := fun a v => by
    rw [map_zsmul, Int.cast_smul_eq_zsmul]
  let κ' : (G →₀ ZMod 2) →ₗ[ZMod 2] G →₀ ZMod 2 :=
    Finsupp.linearCombination (ZMod 2) fun x => r (κ (Finsupp.single x 1))
  have hsingle : ∀ x (a : ℤ), r (Finsupp.single x a) = Finsupp.single x (a : ZMod 2) :=
    fun x a => by simp [r]
  have hδ : ∀ v, r (δ v) = ε (r v) := fun v => by
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add v w hv hw => simp only [map_add, hv, hw]
    | single x a =>
      rw [hsingle]
      simp only [δ, ε, Finsupp.linearCombination_single, hr]
      congr 1
      rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, map_sum]
      exact Finset.sum_congr rfl fun y _ => by rw [hsingle, hm]
  have hκ' : ∀ v, r (κ v) = κ' (r v) := fun v => by
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add v w hv hw => simp only [map_add, hv, hw]
    | single x a =>
      rw [hsingle]
      simp only [κ', Finsupp.linearCombination_single]
      rw [← hr, ← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
  refine subsingleton_of_forall_eq 0 fun u => ?_
  obtain ⟨⟨u, hu⟩, rfl⟩ := Submodule.mkQ_surjective _ u
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  obtain ⟨v, rfl⟩ := Finsupp.mapRange_surjective (Int.castAddHom (ZMod 2)) (map_zero _)
    (ZMod.intCast_surjective (n := 2)) u
  refine ⟨κ' (r v), ?_⟩
  change ε (κ' (r v)) = r v
  conv_rhs => rw [← hκ v, map_add, hδ, hκ', hκ', hδ, show ε (r v) = 0 from LinearMap.mem_ker.1 hu,
    map_zero, add_zero]

end FarFloer
