import Canon.Lemmas.ComplementaryLemmas.ConstructibleSheaf.LocallyConstantKernel
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.CategoryTheory.ObjectProperty.Extensions
import Mathlib.CategoryTheory.ObjectProperty.Kernels
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic

/-!
# Local systems form a weak Serre subcategory

On every topological space the locally constant sheaves of vector spaces with finite-dimensional
stalks are closed under kernels, cokernels and extensions.

## Main definitions

* `ComplementaryLemmas.localSystems`: the locally constant sheaves with finitely generated stalks.
-/

universe u

open CategoryTheory Limits TopologicalSpace Opposite TopCat.Sheaf TopCat.Sheaf.Microlocal
  MicrolocalSheaf

noncomputable section

namespace ComplementaryLemmas

/-- Finitely many neighbourhoods of a point contain a common one. -/
theorem exists_opens_le {X ι : Type*} [TopologicalSpace X] [Finite ι] {x : X} (N : ι → Opens X)
    (h : ∀ i, x ∈ N i) : ∃ M : Opens X, x ∈ M ∧ ∀ i, M ≤ N i :=
  ⟨⟨⋂ i, N i, isOpen_iInter_of_finite fun i ↦ (N i).isOpen⟩, Set.mem_iInter.2 h,
    fun i ↦ Set.iInter_subset _ i⟩

section Ring

variable {k : Type u} [Ring k] {X : TopCat.{u}} {F G : X.Sheaf (ModuleCat.{u} k)}

/-- Near a point a map of sheaves is one linear map between the fibres of two frames, if the first
fibre is finitely generated. -/
theorem exists_linearMap_near (f : F ⟶ G) {U : Opens X} (φ : Frame F U) (ψ : Frame G U)
    [Module.Finite k φ.fiber] {x : X} (hx : x ∈ U) : ∃ (N : Opens X) (hN : N ≤ U), x ∈ N ∧
      ∃ A : φ.fiber →ₗ[k] ψ.fiber, ∀ (y : X) (hy : y ∈ N) a,
        stalkLinearMap f y (φ.equiv y (hN hy) a) = ψ.equiv y (hN hy) (A a) := by
  let A : φ.fiber →ₗ[k] ψ.fiber := (ψ.equiv x hx).symm.toLinearMap ∘ₗ stalkLinearMap f x ∘ₗ
    (φ.equiv x hx).toLinearMap
  have key (a : φ.fiber) : ∃ N : Opens X, ∃ hN : N ≤ U, x ∈ N ∧ ∀ (y : X) (hy : y ∈ N),
      stalkLinearMap f y (φ.equiv y (hN hy) a) = ψ.equiv y (hN hy) (A a) := by
    obtain ⟨N, hN, hN', hxN, b, hb⟩ := ψ.exists_germ_eq_sec (f.hom.app (op U) (φ.sec a)) x hx hx
    have h (y : X) (hy : y ∈ N) : stalkLinearMap f y (φ.equiv y (hN hy) a) = ψ.equiv y (hN hy) b :=
      (TopCat.Presheaf.stalkFunctor_map_germ_apply U y (hN hy) f.hom (φ.sec a)).trans (hb y hy)
    refine ⟨N, hN, hxN, fun y hy ↦ (h y hy).trans (congrArg _ ?_)⟩
    exact (LinearEquiv.eq_symm_apply _).2 (h x hxN).symm
  obtain ⟨n, s, hs⟩ := Module.Finite.exists_fin (R := k) (M := φ.fiber)
  choose N hN hxN hA using key
  obtain ⟨M, hxM, hM⟩ := exists_opens_le (fun i ↦ N (s i)) fun i ↦ hxN (s i)
  refine ⟨U ⊓ M, inf_le_left, ⟨hx, hxM⟩, A, fun y hy a ↦ ?_⟩
  exact LinearMap.congr_fun (LinearMap.ext_on_range (v := s) (f := stalkLinearMap f y ∘ₗ
    (φ.equiv y hy.1).toLinearMap) (g := (ψ.equiv y hy.1).toLinearMap ∘ₗ A) hs
      fun i ↦ hA (s i) y (hM i hy.2)) a

/-- If a map of sheaves is one linear map between the fibres of two frames, its cokernel has a
frame, with the cokernel of the linear map as fibre. -/
theorem exists_frame_cokernel (f : F ⟶ G) {U : Opens X} (φ : Frame F U) (ψ : Frame G U)
    (A : φ.fiber →ₗ[k] ψ.fiber) (hA : ∀ (x : X) (hx : x ∈ U) a,
      stalkLinearMap f x (φ.equiv x hx a) = ψ.equiv x hx (A a)) :
    ∃ χ : Frame (cokernel f) U, χ.fiber = ModuleCat.of k (ψ.fiber ⧸ LinearMap.range A) := by
  let Q : X.Sheaf (ModuleCat.{u} k) := cokernel f
  let p : G ⟶ Q := cokernel.π f
  let σ : ψ.fiber →ₗ[k] Q.presheaf.obj (op U) := (p.hom.app (op U)).hom ∘ₗ ψ.sec.hom
  have hσ (x : X) (hx : x ∈ U) (b : ψ.fiber) :
      (Q.presheaf.germ U x hx).hom (σ b) = stalkLinearMap p x (ψ.equiv x hx b) :=
    (TopCat.Presheaf.stalkFunctor_map_germ_apply U x hx p.hom (ψ.sec b)).symm
  -- the germs of the cokernel are the cokernels of the germs
  let S (x : X) : ShortComplex (ModuleCat.{u} k) :=
    (ShortComplex.mk f p (cokernel.condition f)).map (moduleStalk k x)
  have hS (x : X) : (S x).Exact :=
    (ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel f)).map (moduleStalk k x)
  have hp (x : X) (c : F.presheaf.stalk x) : stalkLinearMap p x (stalkLinearMap f x c) = 0 :=
    congrArg (fun g ↦ g.hom c) (S x).zero
  have hker : LinearMap.range A ≤ LinearMap.ker σ := by
    rintro _ ⟨a, rfl⟩
    refine LinearMap.mem_ker.2 (TopCat.Presheaf.section_ext Q U _ _ fun x hx ↦ ?_)
    refine (hσ x hx _).trans ?_
    rw [← hA, hp]
    exact (map_zero (Q.presheaf.germ U x hx).hom).symm
  refine ⟨⟨ModuleCat.of k (ψ.fiber ⧸ LinearMap.range A),
    ModuleCat.ofHom ((LinearMap.range A).liftQ σ hker), fun x hx ↦ ?_⟩, rfl⟩
  rw [ConcreteCategory.isIso_iff_bijective]
  constructor
  · refine (injective_iff_map_eq_zero ((Q.presheaf.germ U x hx).hom ∘ₗ
      (LinearMap.range A).liftQ σ hker)).2 fun b hb ↦ ?_
    obtain ⟨b, rfl⟩ := (LinearMap.range A).mkQ_surjective b
    have hb' : stalkLinearMap p x (ψ.equiv x hx b) = 0 := (hσ x hx b).symm.trans hb
    obtain ⟨c, hc⟩ := (ShortComplex.moduleCat_exact_iff (S x)).1 (hS x) _ hb'
    obtain ⟨a, rfl⟩ := (φ.equiv x hx).surjective c
    exact (Submodule.Quotient.mk_eq_zero _).2
      ⟨a, (ψ.equiv x hx).injective ((hA x hx a).symm.trans hc)⟩
  · intro c
    have : Epi ((moduleStalk k x).map p) := inferInstance
    obtain ⟨b, rfl⟩ := (ModuleCat.epi_iff_surjective ((moduleStalk k x).map p)).1 this c
    obtain ⟨b, rfl⟩ := (ψ.equiv x hx).surjective b
    exact ⟨(LinearMap.range A).mkQ b, hσ x hx b⟩

/-- Near a point an extension of two sheaves with frames has a frame, if the fibre of the quotient
is free and finitely generated. -/
theorem exists_frame_of_shortExact {S : ShortComplex (X.Sheaf (ModuleCat.{u} k))}
    (hS : S.ShortExact) {U : Opens X} (φ : Frame S.X₁ U) (ψ : Frame S.X₃ U)
    [Module.Finite k ψ.fiber] [Module.Free k ψ.fiber] {x : X} (hx : x ∈ U) :
    ∃ N : Opens X, x ∈ N ∧ ∃ χ : Frame S.X₂ N, χ.fiber = ModuleCat.of k (φ.fiber × ψ.fiber) := by
  have hT (y : X) : (S.map (moduleStalk k y)).ShortExact := hS.map_of_exact _
  -- the members of a basis of the fibre of the quotient lift near the point
  have key (b : ψ.fiber) : ∃ (N : Opens X) (hN : N ≤ U) (t : S.X₂.presheaf.obj (op N)), x ∈ N ∧
      ∀ (y : X) (hy : y ∈ N), stalkLinearMap S.g y ((S.X₂.presheaf.germ N y hy).hom t) =
        ψ.equiv y (hN hy) b := by
    obtain ⟨s, hs⟩ := (hT x).moduleCat_surjective_g (ψ.equiv x hx b)
    obtain ⟨V, hxV, t, rfl⟩ := S.X₂.presheaf.exists_germ_eq s
    obtain ⟨N, hNV, hNU, hxN, c, hc⟩ := ψ.exists_germ_eq_sec (S.g.hom.app (op V) t) x hxV hx
    have h (y : X) (hy : y ∈ N) : stalkLinearMap S.g y ((S.X₂.presheaf.germ N y hy).hom
        (S.X₂.presheaf.map (homOfLE hNV).op t)) = ψ.equiv y (hNU hy) c :=
      (congrArg (stalkLinearMap S.g y) (S.X₂.presheaf.germ_res_apply (homOfLE hNV) y hy t)).trans
        ((TopCat.Presheaf.stalkFunctor_map_germ_apply V y (hNV hy) S.g.hom t).trans (hc y hy))
    have hbc : c = b := (ψ.equiv x hx).injective ((hc x hxN).symm.trans
      ((TopCat.Presheaf.stalkFunctor_map_germ_apply V x hxV S.g.hom t).symm.trans hs))
    exact ⟨N, hNU, S.X₂.presheaf.map (homOfLE hNV).op t, hxN, fun y hy ↦ hbc ▸ h y hy⟩
  let B := Module.Free.chooseBasis k ψ.fiber
  choose N hN t hxN ht using key
  obtain ⟨M', hxM', hM'⟩ := exists_opens_le (fun i ↦ N (B i)) fun i ↦ hxN (B i)
  let M := U ⊓ M'
  have hMU : M ≤ U := inf_le_left
  have hM i : M ≤ N (B i) := inf_le_right.trans (hM' i)
  let τ : ψ.fiber →ₗ[k] S.X₂.presheaf.obj (op M) :=
    B.constr ℕ fun i ↦ S.X₂.presheaf.map (homOfLE (hM i)).op (t (B i))
  have hτ (y : X) (hy : y ∈ M) (b : ψ.fiber) :
      stalkLinearMap S.g y ((S.X₂.presheaf.germ M y hy).hom (τ b)) = ψ.equiv y (hMU hy) b := by
    have e : stalkLinearMap S.g y ∘ₗ (S.X₂.presheaf.germ M y hy).hom ∘ₗ τ =
        (ψ.equiv y (hMU hy)).toLinearMap := B.ext fun i ↦ by
      have e₁ : τ (B i) = S.X₂.presheaf.map (homOfLE (hM i)).op (t (B i)) := B.constr_basis ℕ _ i
      refine (congrArg (fun s ↦
        stalkLinearMap S.g y ((S.X₂.presheaf.germ M y hy).hom s)) e₁).trans ?_
      exact (congrArg (stalkLinearMap S.g y)
        (S.X₂.presheaf.germ_res_apply (homOfLE (hM i)) y hy (t (B i)))).trans (ht (B i) y (hM i hy))
    exact LinearMap.congr_fun e b
  let α : φ.fiber →ₗ[k] S.X₂.presheaf.obj (op M) := (S.X₂.presheaf.map (homOfLE hMU).op).hom ∘ₗ
    (S.f.hom.app (op U)).hom ∘ₗ φ.sec.hom
  have hα (y : X) (hy : y ∈ M) (a : φ.fiber) : (S.X₂.presheaf.germ M y hy).hom (α a) =
      stalkLinearMap S.f y (φ.equiv y (hMU hy) a) :=
    (S.X₂.presheaf.germ_res_apply (homOfLE hMU) y hy _).trans
      (TopCat.Presheaf.stalkFunctor_map_germ_apply U y (hMU hy) S.f.hom (φ.sec a)).symm
  refine ⟨M, ⟨hx, hxM'⟩, ⟨ModuleCat.of k (φ.fiber × ψ.fiber), ModuleCat.ofHom (α.coprod τ),
    fun y hy ↦ ?_⟩, rfl⟩
  let D : φ.fiber × ψ.fiber →ₗ[k] S.X₂.presheaf.stalk y :=
    (S.X₂.presheaf.germ M y hy).hom ∘ₗ α.coprod τ
  have hD (c : φ.fiber × ψ.fiber) : D c = stalkLinearMap S.f y (φ.equiv y (hMU hy) c.1) +
      (S.X₂.presheaf.germ M y hy).hom (τ c.2) := by
    rw [← hα y hy c.1, ← map_add]
    rfl
  have hgf (a : S.X₁.presheaf.stalk y) : stalkLinearMap S.g y (stalkLinearMap S.f y a) = 0 :=
    congrArg (fun g ↦ g.hom a) (S.map (moduleStalk k y)).zero
  have hgD (c : φ.fiber × ψ.fiber) : stalkLinearMap S.g y (D c) = ψ.equiv y (hMU hy) c.2 := by
    rw [hD, map_add, hgf, zero_add, hτ]
  rw [ConcreteCategory.isIso_iff_bijective]
  constructor
  · refine (injective_iff_map_eq_zero D).2 fun ⟨a, b⟩ hc ↦ ?_
    have hb : b = 0 := (ψ.equiv y (hMU hy)).map_eq_zero_iff.1 (by rw [← hgD ⟨a, b⟩, hc, map_zero])
    subst hb
    have ha : stalkLinearMap S.f y (φ.equiv y (hMU hy) a) = 0 := by
      rw [← hc, hD, map_zero, map_zero, add_zero]
    have ha' := (hT y).moduleCat_injective_f (ha.trans (map_zero (stalkLinearMap S.f y)).symm)
    rw [(φ.equiv y (hMU hy)).map_eq_zero_iff.1 ha']
    rfl
  · intro s
    obtain ⟨b, hb⟩ := (ψ.equiv y (hMU hy)).surjective (stalkLinearMap S.g y s)
    have h₀ : stalkLinearMap S.g y (s - D ⟨0, b⟩) = 0 := by
      rw [map_sub, hgD, hb, sub_self]
    obtain ⟨c, hc⟩ := (ShortComplex.moduleCat_exact_iff _).1 (hT y).exact _ h₀
    obtain ⟨a, rfl⟩ := (φ.equiv y (hMU hy)).surjective c
    refine ⟨⟨a, b⟩, ?_⟩
    have h₁ : D ⟨a, b⟩ = stalkLinearMap S.f y (φ.equiv y (hMU hy) a) + D ⟨0, b⟩ := by
      rw [hD, hD, map_zero, map_zero, zero_add]
    exact h₁.trans ((congrArg (· + D ⟨0, b⟩) hc).trans (sub_add_cancel s _))

/-- The identifications of the stalks by a restricted frame. -/
theorem restrict_equiv_apply {U N : Opens X} (φ : Frame F U) (h : N ≤ U) (x : X) (hx : x ∈ N)
    (a : φ.fiber) : (φ.restrict h).equiv x hx a = φ.equiv x (h hx) a :=
  F.presheaf.germ_res_apply (homOfLE h) x hx (φ.sec a)

end Ring

variable (k : Type u) [Field k] (X : TopCat.{u})

/-- The local systems: the locally constant sheaves with finite-dimensional stalks. -/
def localSystems : ObjectProperty (X.Sheaf (ModuleCat.{u} k)) := fun F ↦
  F.IsLocallyConstant ∧ ∀ x : X, Module.Finite k (F.presheaf.stalk x)

variable {k X}

/-- A sheaf is a local system if and only if it has finite-dimensional frames near every point. -/
theorem localSystems_iff {F : X.Sheaf (ModuleCat.{u} k)} : localSystems k X F ↔
    ∀ x : X, ∃ U : Opens X, x ∈ U ∧ ∃ φ : Frame F U, Module.Finite k φ.fiber := by
  refine ⟨fun ⟨h, h'⟩ x ↦ ?_, fun h ↦ ⟨fun x ↦ ?_, fun x ↦ ?_⟩⟩
  · obtain ⟨U, hx, hU⟩ := h x
    obtain ⟨φ⟩ := nonempty_frame_of_isConstant F U hU
    have := h' x
    exact ⟨U, hx, φ, Module.Finite.equiv (φ.equiv x hx).symm⟩
  · obtain ⟨U, hx, φ, -⟩ := h x
    exact ⟨U, hx, isConstant_of_frame φ⟩
  · obtain ⟨U, hx, φ, hφ⟩ := h x
    exact Module.Finite.equiv (φ.equiv x hx)

instance isClosedUnderIsomorphisms_localSystems :
    (localSystems k X).IsClosedUnderIsomorphisms where
  of_iso e h := localSystems_iff.2 fun x ↦ by
    obtain ⟨U, hx, φ, hφ⟩ := localSystems_iff.1 h x
    exact ⟨U, hx, φ.ofIso ((sheafToPresheaf _ _).mapIso e), hφ⟩

/-- A map of local systems is near every point one linear map between the fibres of two frames. -/
theorem exists_frames {F G : X.Sheaf (ModuleCat.{u} k)} (f : F ⟶ G) (hF : localSystems k X F)
    (hG : localSystems k X G) (x : X) : ∃ N : Opens X, x ∈ N ∧ ∃ (φ : Frame F N) (ψ : Frame G N)
      (A : φ.fiber →ₗ[k] ψ.fiber), Module.Finite k φ.fiber ∧ Module.Finite k ψ.fiber ∧
        ∀ (y : X) (hy : y ∈ N) a, stalkLinearMap f y (φ.equiv y hy a) = ψ.equiv y hy (A a) := by
  obtain ⟨U, hxU, φ, hφ⟩ := localSystems_iff.1 hF x
  obtain ⟨V, hxV, ψ, hψ⟩ := localSystems_iff.1 hG x
  have : Module.Finite k (φ.restrict (inf_le_left : U ⊓ V ≤ U)).fiber := hφ
  obtain ⟨N, hN, hxN, A, hA⟩ := exists_linearMap_near f (φ.restrict (inf_le_left : U ⊓ V ≤ U))
    (ψ.restrict inf_le_right) ⟨hxU, hxV⟩
  refine ⟨N, hxN, (φ.restrict inf_le_left).restrict hN, (ψ.restrict inf_le_right).restrict hN, A,
    hφ, hψ, fun y hy a ↦ ?_⟩
  exact (congrArg (stalkLinearMap f y) (restrict_equiv_apply _ hN y hy a)).trans
    ((hA y hy a).trans (restrict_equiv_apply (ψ.restrict inf_le_right) hN y hy (A a)).symm)

/-- The kernel of a map of local systems is a local system. -/
theorem localSystems_kernel {F G : X.Sheaf (ModuleCat.{u} k)} (f : F ⟶ G)
    (hF : localSystems k X F) (hG : localSystems k X G) : localSystems k X (kernel f) := by
  refine localSystems_iff.2 fun x ↦ ?_
  obtain ⟨N, hx, φ, ψ, A, hφ, hψ, hA⟩ := exists_frames f hF hG x
  obtain ⟨χ, hχ⟩ := exists_frame_kernel f φ ψ A hA
  exact ⟨N, hx, χ, hχ ▸ inferInstanceAs (Module.Finite k (LinearMap.ker A))⟩

/-- The cokernel of a map of local systems is a local system. -/
theorem localSystems_cokernel {F G : X.Sheaf (ModuleCat.{u} k)} (f : F ⟶ G)
    (hF : localSystems k X F) (hG : localSystems k X G) : localSystems k X (cokernel f) := by
  refine localSystems_iff.2 fun x ↦ ?_
  obtain ⟨N, hx, φ, ψ, A, hφ, hψ, hA⟩ := exists_frames f hF hG x
  obtain ⟨χ, hχ⟩ := exists_frame_cokernel f φ ψ A hA
  exact ⟨N, hx, χ, hχ ▸ inferInstanceAs (Module.Finite k (ψ.fiber ⧸ LinearMap.range A))⟩

/-- An extension of local systems is a local system. -/
theorem localSystems_of_shortExact {S : ShortComplex (X.Sheaf (ModuleCat.{u} k))}
    (hS : S.ShortExact) (h₁ : localSystems k X S.X₁) (h₃ : localSystems k X S.X₃) :
    localSystems k X S.X₂ := by
  refine localSystems_iff.2 fun x ↦ ?_
  obtain ⟨U, hxU, φ, hφ⟩ := localSystems_iff.1 h₁ x
  obtain ⟨V, hxV, ψ, hψ⟩ := localSystems_iff.1 h₃ x
  have : Module.Finite k (ψ.restrict (inf_le_right : U ⊓ V ≤ V)).fiber := hψ
  obtain ⟨N, hxN, χ, hχ⟩ := exists_frame_of_shortExact hS (φ.restrict (inf_le_left : U ⊓ V ≤ U))
    (ψ.restrict inf_le_right) ⟨hxU, hxV⟩
  exact ⟨N, hxN, χ, hχ ▸ inferInstanceAs (Module.Finite k (φ.fiber × ψ.fiber))⟩

end ComplementaryLemmas
