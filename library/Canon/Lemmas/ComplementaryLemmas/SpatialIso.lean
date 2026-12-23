import Canon.AlgebraicGeometry.Perfectoid.Diamond.LocallySpatial
import Mathlib.CategoryTheory.Limits.Shapes.KernelPair
import Mathlib.CategoryTheory.Subfunctor.Image

/-!
# Locally spatial diamonds and isomorphisms

A sheaf isomorphic to a spatial or locally spatial v-sheaf, to a diamond or to a locally spatial
diamond is one too: `ComplementaryLemmas.Diamond.IsLocallySpatialDiamond.of_iso`.
-/

universe u v w

open CategoryTheory Opposite Limits Topology

namespace ComplementaryLemmas.Diamond

open AlgebraicGeometry.Perfectoid

variable {C : Type u} [Category.{v} C] {P : PerfdData.{u, v, w} C} {F G : Cᵒᵖ ⥤ Type v}

/-- An isomorphism carries covering families to covering families. -/
theorem jointlyCovers_of_iso (e : F ≅ G) {ι : Type*} {X : ι → C} {s : ∀ i, F.obj (op (X i))}
    (h : P.JointlyCovers F X s) : P.JointlyCovers G X fun i => e.hom.app _ (s i) := by
  intro T x
  refine P.vTopology.superset_covering ?_ (h T (e.inv.app _ x))
  rintro T' g ⟨W, a, b, ⟨i, c, hc⟩, rfl⟩
  refine ⟨W, a, b, ⟨i, c, ?_⟩, rfl⟩
  have := congrArg (e.hom.app (op W)) hc
  rw [NatTrans.naturality_apply, NatTrans.naturality_apply] at this
  simpa using this

/-- A presheaf isomorphic to a quasicompact one is quasicompact. -/
theorem isQuasiCompact_of_iso (e : F ≅ G) (h : P.IsQuasiCompact F) : P.IsQuasiCompact G := by
  intro ι X s hs
  obtain ⟨t, ht⟩ := h ι X _ (jointlyCovers_of_iso e.symm hs)
  exact ⟨t, by simpa using jointlyCovers_of_iso e ht⟩

/-- A presheaf isomorphic to a quasiseparated one is quasiseparated. -/
theorem isQuasiSeparated_of_iso (e : F ≅ G) (h : P.IsQuasiSeparated F) : P.IsQuasiSeparated G :=
  fun H K a b hH hK => isQuasiCompact_of_iso (asIso (pullback.map (a ≫ e.inv) (b ≫ e.inv) a b
    (𝟙 _) (𝟙 _) e.hom (by simp) (by simp))) (h H K (a ≫ e.inv) (b ≫ e.inv) hH hK)

/-- The isomorphism from `K ⊆ F` to the corresponding subfunctor of `G`. -/
def preimageIso (e : F ≅ G) (K : Subfunctor F) : K.toFunctor ≅ (K.preimage e.inv).toFunctor :=
  NatIso.ofComponents (fun U => Equiv.toIso
    { toFun x := ⟨e.hom.app U x.1, by simpa using x.2⟩
      invFun y := ⟨e.inv.app U y.1, y.2⟩
      left_inv x := Subtype.ext (by simp)
      right_inv y := Subtype.ext (by simp) }) fun f => ConcreteCategory.hom_ext _ _ fun x =>
    Subtype.ext (NatTrans.naturality_apply e.hom f x.1)

/-- An isomorphism carries open subsheaves to open subsheaves. -/
theorem isOpenSubfunctor_preimage (p : G ⟶ F) {K : Subfunctor F} (h : P.IsOpenSubfunctor K) :
    P.IsOpenSubfunctor (K.preimage p) := by
  intro T s
  obtain ⟨U, hU, h⟩ := h T (p.app _ s)
  refine ⟨U, hU, fun T' g => ?_⟩
  rw [← h, ← NatTrans.naturality_apply]
  rfl

/-- A sheaf isomorphic to a spatial v-sheaf is spatial. -/
theorem isSpatial_of_iso (e : F ≅ G) (h : P.IsSpatial F) : P.IsSpatial G := by
  obtain ⟨h₁, h₂, h₃, X, f, hf, hb⟩ := h
  refine ⟨(Presheaf.isSheaf_of_iso_iff e).1 h₁, isQuasiCompact_of_iso e h₂,
    isQuasiSeparated_of_iso e h₃, X, f ≫ e.hom, inferInstance, ?_⟩
  have hr : P.presentationRel (f ≫ e.hom) = P.presentationRel f := by
    funext x y
    refine propext (exists_congr fun T => exists_congr fun t => exists₂_congr fun a b =>
      and_congr_left fun _ => ?_)
    exact (e.app (op T)).toEquiv.injective.eq_iff
  have key : ∀ r : P.space.obj X → P.space.obj X → Prop, r = P.presentationRel f →
      TopologicalSpace.IsTopologicalBasis {V : Set (Quot r) | ∃ K : Subfunctor G, P.IsOpenSubfunctor K ∧
        P.IsQuasiCompact K.toFunctor ∧ V = Quot.mk _ '' {x | ∃ (T : C) (t : P.space.obj T)
          (g : T ⟶ X), P.space.map g t = x ∧ (f ≫ e.hom).app (op T) g ∈ K.obj (op T)}} := by
    rintro _ rfl
    convert hb using 1
    ext V
    constructor
    · rintro ⟨K, hK, hq, rfl⟩
      refine ⟨K.preimage e.hom, isOpenSubfunctor_preimage _ hK,
        isQuasiCompact_of_iso (preimageIso e.symm K) hq, rfl⟩
    · rintro ⟨K, hK, hq, rfl⟩
      refine ⟨K.preimage e.inv, isOpenSubfunctor_preimage _ hK,
        isQuasiCompact_of_iso (preimageIso e K) hq, ?_⟩
      congr! 9
      simp
  exact key _ hr

/-- A sheaf isomorphic to a locally spatial v-sheaf is locally spatial. -/
theorem isLocallySpatial_of_iso (e : F ≅ G) (h : P.IsLocallySpatial F) : P.IsLocallySpatial G := by
  obtain ⟨h, S, hS, hc⟩ := h
  refine ⟨(Presheaf.isSheaf_of_iso_iff e).1 h, (Subfunctor.preimage · e.inv) '' S, ?_, ?_⟩
  · rintro _ ⟨K, hK, rfl⟩
    exact ⟨isOpenSubfunctor_preimage _ (hS K hK).1, isSpatial_of_iso (preimageIso e K) (hS K hK).2⟩
  · refine top_le_iff.1 fun U x _ => P.vTopology.superset_covering ?_
      (show (sSup S).sieveOfSection (e.inv.app U x) ∈ P.vTopology U.unop from
        hc.ge U (Set.mem_univ (e.inv.app U x)))
    rintro V g ⟨_, ⟨K, hK, rfl⟩, hg⟩
    refine ⟨_, ⟨_, ⟨K, hK, rfl⟩, rfl⟩, ?_⟩
    change e.inv.app (op V) (G.map g.op x) ∈ K.obj (op V)
    rwa [NatTrans.naturality_apply]

/-- A sheaf isomorphic to a diamond is a diamond. -/
theorem IsDiamond.of_iso (e : F ≅ G) (h : IsDiamond P F) : IsDiamond P G := by
  obtain ⟨h, X, R, s, t, π, hs, ht, hk, hπ⟩ := h
  exact ⟨Presieve.isSheaf_iso _ e h, X, R, s, t, π ≫ e.hom, hs, ht, IsKernelPair.comp_of_mono hk,
    inferInstance⟩

/-- A sheaf isomorphic to a locally spatial diamond is a locally spatial diamond. -/
theorem IsLocallySpatialDiamond.of_iso (e : F ≅ G) (h : IsLocallySpatialDiamond P F) :
    IsLocallySpatialDiamond P G :=
  ⟨h.1.of_iso e, isLocallySpatial_of_iso e h.2⟩

end ComplementaryLemmas.Diamond
