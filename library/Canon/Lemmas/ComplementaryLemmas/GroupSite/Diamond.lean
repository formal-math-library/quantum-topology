import Canon.AlgebraicGeometry.Perfectoid.Diamond.LocallySpatial
import Canon.Lemmas.ComplementaryLemmas.GroupSite.Basic
import Mathlib.CategoryTheory.Limits.Shapes.KernelPair

/-!
# Representable sheaves are diamonds

Identities of affinoid perfectoid spaces are pro-étale, so a representable pro-étale sheaf is a
diamond. On the v-site `ComplementaryLemmas.GroupSite.data G` the representable sheaf is a locally spatial
diamond, and the one-point sheaf is a diamond only for trivial `G`.
-/

universe u v w

open CategoryTheory Opposite Limits Topology

namespace ComplementaryLemmas.Diamond

open AlgebraicGeometry.Perfectoid

variable {C : Type u} [Category.{v} C] (P : PerfdData.{u, v, w} C) {X Y : C}

variable (X) in
/-- Identities are finite étale. -/
theorem isFiniteEtale_id : IsFiniteEtale P (𝟙 X) := by
  unfold IsFiniteEtale
  simp only [op_id, CategoryTheory.Functor.map_id, Category.id_comp]
  exact ⟨RingHom.Finite.id _, RingHom.Etale.of_bijective Function.bijective_id, fun g φ h =>
    ⟨g, ⟨Category.comp_id g, h.symm⟩, fun k hk => (Category.comp_id k).symm.trans hk.1⟩⟩

/-- Identities are étale. -/
theorem isEtale_id (h : P.openImmersion (𝟙 X)) : IsEtale P (𝟙 X) :=
  fun x => ⟨X, X, X, 𝟙 X, 𝟙 X, 𝟙 X, 𝟙 X, h, h, isFiniteEtale_id P X, h, ⟨x, by simp⟩, by simp⟩

/-- An étale map of affinoid perfectoid spaces is affinoid pro-étale. -/
theorem isAffinoidProEtale_of_isEtale {f : X ⟶ Y} (hf : IsEtale P f) (hX : P.IsAffinoid X)
    (hY : P.IsAffinoid Y) : IsAffinoidProEtale P f :=
  ⟨hX, hY, Discrete PUnit, inferInstance, inferInstance, (Functor.const _).obj (Over.mk f),
    𝟙 _, fun _ => ⟨hX, hf⟩, ⟨{
      lift s := s.π.app ⟨⟨⟩⟩
      fac _ _ := Category.comp_id _
      uniq _ m hm := (Category.comp_id m).symm.trans (hm ⟨⟨⟩⟩) }⟩⟩

/-- The identity of an affinoid perfectoid space is pro-étale. -/
theorem isProEtale_id (hX : P.IsAffinoid X) (h : P.openImmersion (𝟙 X)) : IsProEtale P (𝟙 X) :=
  fun x => ⟨X, X, 𝟙 X, 𝟙 X, 𝟙 X, h, h, ⟨x, by simp⟩,
    isAffinoidProEtale_of_isEtale P (isEtale_id P h) hX hX, rfl⟩

/-- A pro-étale sheaf represented by an affinoid perfectoid space is a diamond. -/
theorem isDiamond_yoneda (hX : P.IsAffinoid X) (h : P.openImmersion (𝟙 X))
    (hs : Presieve.IsSheaf (proEtaleTopology P) (yoneda.obj X)) : IsDiamond P (yoneda.obj X) :=
  ⟨hs, X, X, 𝟙 X, 𝟙 X, 𝟙 _, isProEtale_id P hX h, isProEtale_id P hX h, by
    rw [CategoryTheory.Functor.map_id]
    exact IsKernelPair.id_of_mono _, inferInstance⟩

end ComplementaryLemmas.Diamond

namespace ComplementaryLemmas.GroupSite

open ComplementaryLemmas.Diamond

variable {G : Type} [Group G]

/-- Every covering sieve of the pro-étale topology is the maximal sieve. -/
theorem eq_top_of_proEtale {Y : SingleObj G} {S : Sieve Y}
    (hS : S ∈ proEtaleTopology (data G) Y) : S = ⊤ := by
  have hle : proEtaleTopology (data G) ≤ ⊥ := by
    rw [proEtaleTopology, Precoverage.toGrothendieck_eq_sInf]
    refine sInf_le fun Y R hR => ?_
    obtain ⟨s, V, -, hV⟩ := hR.2 Set.univ isOpen_univ
      (isCompact_univ_iff.2 (inferInstanceAs (CompactSpace PUnit)))
    obtain ⟨⟨Z, f, hf⟩, -⟩ := Set.mem_iUnion.1 (hV ▸ Set.mem_univ PUnit.unit)
    rw [GrothendieckTopology.bot_covering, ← Sieve.id_mem_iff_eq_top]
    exact ⟨Z, inv f, f, hf, IsIso.inv_hom_id f⟩
  exact GrothendieckTopology.bot_covering.1 (hle Y hS)

/-- The diamonds are the presheaves isomorphic to the representable one: the sets on which `G` acts
freely and transitively. -/
theorem isDiamond_iff (F : (SingleObj G)ᵒᵖ ⥤ Type) :
    IsDiamond (data G) F ↔ Nonempty (yoneda.obj (SingleObj.star G) ≅ F) := by
  constructor
  · rintro ⟨-, X, R, s, t, π, -, -, hπ, hsurj⟩
    have : Mono π := IsKernelPair.mono_of_isIso_fst hπ
    have : IsIso π := by
      rw [NatTrans.isIso_iff_isIso_app]
      refine fun T => (isIso_iff_bijective _).2
        ⟨(mono_iff_injective _).1 inferInstance, fun x => ?_⟩
      obtain ⟨y, hy⟩ := Sieve.id_mem_iff_eq_top.2 (eq_top_of_proEtale (hsurj.1 x))
      exact ⟨y, hy.trans (F.map_id_apply T x)⟩
    exact ⟨asIso π⟩
  · rintro ⟨e⟩
    refine ⟨fun _ _ hS => by rw [eq_top_of_proEtale hS]; exact Presieve.isSheafFor_top F,
      SingleObj.star G, SingleObj.star G, 𝟙 _, 𝟙 _, e.hom, isProEtale_id _ trivial trivial,
      isProEtale_id _ trivial trivial, ?_, inferInstance⟩
    rw [CategoryTheory.Functor.map_id]
    exact IsKernelPair.id_of_mono _

end ComplementaryLemmas.GroupSite
