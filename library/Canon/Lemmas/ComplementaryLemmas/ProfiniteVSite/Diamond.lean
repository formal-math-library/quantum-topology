import Canon.Lemmas.ComplementaryLemmas.GroupSite.Diamond
import Canon.Lemmas.ComplementaryLemmas.ProfiniteVSite.Proper
import Mathlib.Topology.DiscreteQuotient

/-!
# Profinite sets are diamonds

On the v-site of profinite sets every map is pro-étale, so the pro-étale topology is the v-topology
and the sheaf of a profinite set is a locally spatial diamond.

* `ComplementaryLemmas.ProfiniteVSite.isProEtale`: for a map `f : X ⟶ Y` of profinite sets, `X` is the
  limit over the finite quotients `Q` of `X` and `R` of `Y` of the set of points `(y, q)` of `Y × Q`
  for which some `x` has image `q` in `Q` and `f x` has the same image in `R` as `y`.
* `ComplementaryLemmas.ProfiniteVSite.proEtaleTopology_eq`
* `ComplementaryLemmas.ProfiniteVSite.isLocallySpatialDiamond_yoneda`
-/

open CategoryTheory Opposite Limits Topology AlgebraicGeometry.Perfectoid PerfdData

namespace ComplementaryLemmas.ProfiniteVSite

open Diamond

variable {K : Type} [TopologicalSpace K] [CommRing K] [IsTopologicalRing K]

/-- A map to a profinite set is continuous if its composites with the discrete quotients are. -/
theorem continuous_of_forall_proj {T X : Type*} [TopologicalSpace T] [TopologicalSpace X]
    [CompactSpace X] [T2Space X] [TotallyDisconnectedSpace X] {g : T → X}
    (h : ∀ Q : DiscreteQuotient X, Continuous fun t => Q.proj (g t)) : Continuous g := by
  refine isTopologicalBasis_isClopen.continuous_iff.2 fun V hV => ?_
  let Q := DiscreteQuotient.ofIsClopen hV
  have h' : g ⁻¹' V = (fun t => Q.proj (g t)) ⁻¹' (Q.proj '' V) := by
    refine subset_antisymm (fun t ht => ⟨_, ht, rfl⟩) ?_
    rintro t ⟨x, hx, ht⟩
    exact (Quotient.exact ht).1 hx
  rw [h']
  exact (isOpen_discrete _).preimage (h Q)

variable {X Y : Profinite.{0}} (f : X ⟶ Y)

/-- The points of `Y × Q` near the image of `X`, for finite quotients `Q` of `X` and `R` of `Y`. -/
def near (Q : DiscreteQuotient X) (R : DiscreteQuotient Y) : Set (Y × Q) :=
  {a | ∃ x, Q.proj x = a.2 ∧ R.proj (f x) = R.proj a.1}

/-- These points form an open and closed subset. -/
theorem isClopen_near (Q : DiscreteQuotient X) (R : DiscreteQuotient Y) : IsClopen (near f Q R) :=
  (isClopen_discrete {b : R × Q | ∃ x, Q.proj x = b.2 ∧ R.proj (f x) = b.1}).preimage
    ((R.proj_continuous.comp continuous_fst).prodMk continuous_snd)

instance (Q : DiscreteQuotient X) (R : DiscreteQuotient Y) : CompactSpace (near f Q R) :=
  isCompact_iff_compactSpace.1 (isClopen_near f Q R).1.isCompact

/-- The approximations of `f` by open subsets of products of `Y` with finite sets. -/
def approximation : DiscreteQuotient X × DiscreteQuotient Y ⥤ Over Y where
  obj p := Over.mk (Y := Profinite.of (near f p.1 p.2)) (CompHausLike.ofHom _
    ⟨fun a => a.1.1, continuous_fst.comp continuous_subtype_val⟩)
  map {p q} h := Over.homMk (CompHausLike.ofHom _ ⟨fun a => ⟨(a.1.1,
    DiscreteQuotient.ofLE (leOfHom h.1) a.1.2), by
      obtain ⟨x, hx, hx'⟩ := a.2
      refine ⟨x, ?_, ?_⟩
      · rw [← hx, DiscreteQuotient.ofLE_proj]
      · simpa using congrArg (DiscreteQuotient.ofLE (leOfHom h.2)) hx'⟩, by fun_prop⟩) rfl
  map_id p := Over.OverMorphism.ext (ConcreteCategory.hom_ext (C := Profinite) _ _ fun a =>
    Subtype.ext (Prod.ext rfl (DiscreteQuotient.ofLE_refl_apply _)))
  map_comp h k := Over.OverMorphism.ext (ConcreteCategory.hom_ext (C := Profinite) _ _ fun a =>
    Subtype.ext (Prod.ext rfl
      (DiscreteQuotient.ofLE_ofLE (leOfHom h.1) (leOfHom k.1) a.1.2).symm))

/-- The maps from `X` to the approximations. -/
def toApproximation : (Functor.const _).obj (Over.mk f) ⟶ approximation f where
  app p := Over.homMk (V := (approximation f).obj p) (CompHausLike.ofHom _
    ⟨fun x => (⟨(f x, p.1.proj x), x, rfl, rfl⟩ : near f p.1 p.2),
      ((ConcreteCategory.hom f).continuous.prodMk p.1.proj_continuous).subtype_mk _⟩) rfl
  naturality _ _ h := Over.OverMorphism.ext (ConcreteCategory.hom_ext (C := Profinite) _ _ fun x =>
    Subtype.ext (Prod.ext rfl (DiscreteQuotient.ofLE_proj (leOfHom h.1) x).symm))

section Cone

variable {f} (s : Cone (approximation f)) {p q : DiscreteQuotient X × DiscreteQuotient Y}

variable (p) in
/-- The component of a cone at an approximation. -/
def component (t : s.pt.left) : near f p.1 p.2 :=
  (s.π.app p).left t

variable (p) in
/-- The components are continuous. -/
theorem continuous_component : Continuous (component s p) :=
  (ConcreteCategory.hom (s.π.app p).left).continuous

/-- The components are compatible. -/
theorem component_map (h : p ⟶ q) (t : s.pt.left) :
    (component s q t).1.2 = DiscreteQuotient.ofLE (leOfHom h.1) (component s p t).1.2 :=
  congrArg (fun u : s.pt ⟶ (approximation f).obj q => (u.left t : near f q.1 q.2).1.2)
    (s.w h).symm

/-- The components are maps over `Y`. -/
theorem component_fst (t : s.pt.left) : (component s p t).1.1 = s.pt.hom t :=
  congrArg (fun u : s.pt.left ⟶ Y => u t) (Over.w (s.π.app p))

/-- A cone comes from a map to `X`. -/
theorem exists_lift : ∃ g : s.pt.left ⟶ X, g ≫ f = s.pt.hom ∧
    ∀ (p) (t : s.pt.left), p.1.proj (g t) = (component s p t).1.2 := by
  have h (t : s.pt.left) : ∃ x : X, ∀ Q : DiscreteQuotient X,
      Q.proj x = (component s (Q, ⊤) t).1.2 :=
    DiscreteQuotient.exists_of_compat _ fun A B h => (component_map s
      (show (A, (⊤ : DiscreteQuotient Y)) ⟶ (B, ⊤) from (homOfLE h, 𝟙 _)) t).symm
  choose g hg using h
  have hg' (p) (t : s.pt.left) : p.1.proj (g t) = (component s p t).1.2 :=
    (hg t p.1).trans ((component_map s
      (show p ⟶ (p.1, (⊤ : DiscreteQuotient Y)) from (𝟙 _, homOfLE le_top)) t).trans
        (DiscreteQuotient.ofLE_refl_apply _))
  refine ⟨CompHausLike.ofHom _ ⟨g, continuous_of_forall_proj fun Q => ?_⟩, ?_, hg'⟩
  · exact (continuous_snd.comp (continuous_subtype_val.comp
      (continuous_component s (Q, ⊤)))).congr fun t => (hg t Q).symm
  · refine ConcreteCategory.hom_ext (C := Profinite) _ _ fun t => ?_
    let φ : C(X, Y) := ConcreteCategory.hom f
    refine DiscreteQuotient.eq_of_forall_proj_eq fun R => ?_
    obtain ⟨x, hx, hx'⟩ := (component s (R.comap φ, R) t).2
    have h : (R.comap φ).toSetoid (g t) x :=
      Quotient.exact ((hg' (R.comap φ, R) t).trans hx.symm)
    exact Eq.trans (Quotient.sound h) (hx'.trans (congrArg R.proj (component_fst s t)))

end Cone

/-- `X` is the limit of the approximations. -/
theorem nonempty_isLimit : Nonempty (IsLimit (Cone.mk (Over.mk f) (toApproximation f))) := by
  choose g hg hg' using exists_lift (f := f)
  exact ⟨{
    lift s := Over.homMk (g s) (hg s)
    fac s p := Over.OverMorphism.ext (ConcreteCategory.hom_ext (C := Profinite) _ _ fun t =>
      Subtype.ext (Prod.ext ((congrArg (fun u : s.pt.left ⟶ Y => u t) (hg s)).trans
        (component_fst s t).symm) (hg' s p t)))
    uniq s m hm := Over.OverMorphism.ext (ConcreteCategory.hom_ext (C := Profinite) _ _ fun t =>
      DiscreteQuotient.eq_of_forall_proj_eq fun Q => Eq.trans (congrArg (fun u : s.pt ⟶
        (approximation f).obj (Q, ⊤) => (u.left t : near f Q ⊤).1.2) (hm (Q, ⊤)))
          (hg' s (Q, ⊤) t).symm) }⟩

/-- A map of profinite sets that is locally an open embedding is étale. -/
theorem isEtale_of_isOpenMap {Z : Profinite.{0}} (g : Z ⟶ Y) (hg : IsOpenMap g)
    (h : ∀ z : Z, ∃ V : Set Z, IsClopen V ∧ z ∈ V ∧ Set.InjOn g V) : IsEtale (perfdData K) g := by
  intro z
  obtain ⟨V, hV, hz, hi⟩ := h z
  have := isCompact_iff_compactSpace.1 hV.1.isCompact
  let i : Profinite.of V ⟶ Z := CompHausLike.ofHom _ ⟨Subtype.val, continuous_subtype_val⟩
  have h₁ : (perfdData K).openImmersion i := hV.2.isOpenEmbedding_subtypeVal
  have h₂ : (perfdData K).openImmersion (i ≫ g) :=
    .of_continuous_injective_isOpenMap (ConcreteCategory.hom (i ≫ g)).continuous
      (fun a b hab => Subtype.ext (hi a.2 b.2 hab)) (hg.comp hV.2.isOpenMap_subtype_val)
  exact ⟨_, _, _, i, 𝟙 _, 𝟙 _, i ≫ g, h₁, .id, isFiniteEtale_id _ _, h₂, ⟨⟨z, hz⟩, rfl⟩, rfl⟩

/-- The approximations are étale over `Y`. -/
theorem isEtale_approximation (p : DiscreteQuotient X × DiscreteQuotient Y) :
    IsEtale (perfdData K) ((approximation f).obj p).hom := by
  have h := isClopen_near f p.1 p.2
  refine isEtale_of_isOpenMap (Z := Profinite.of (near f p.1 p.2)) _
    (isOpenMap_fst.comp h.2.isOpenMap_subtype_val) fun z => ⟨{a | a.1.2 = z.1.2}, ?_, rfl, ?_⟩
  · exact (isClopen_discrete {z.1.2}).preimage (continuous_snd.comp continuous_subtype_val)
  · exact fun a ha b hb hab => Subtype.ext (Prod.ext hab (Eq.trans ha (Eq.symm hb)))

/-- **Every map of profinite sets is pro-étale.** -/
theorem isProEtale : IsProEtale (perfdData K) f := fun x =>
  ⟨X, Y, 𝟙 X, f, 𝟙 Y, .id, .id, ⟨x, rfl⟩, ⟨trivial, trivial, _, _, inferInstance,
    approximation f, toApproximation f, fun p => ⟨trivial, isEtale_approximation f p⟩,
      nonempty_isLimit f⟩, rfl⟩

variable (K) in
/-- **On profinite sets the pro-étale topology is the v-topology.** -/
theorem proEtaleTopology_eq : proEtaleTopology (perfdData K) = (perfdData K).vTopology := by
  refine le_antisymm ?_ fun T S hS => ?_
  · rw [proEtaleTopology, Precoverage.toGrothendieck_eq_sInf]
    refine sInf_le fun Y R hR => ?_
    obtain ⟨s, V, -, hV⟩ := hR.2 Set.univ isOpen_univ (isCompact_univ (X := Y))
    refine mem_vTopology_of_finite (fun i => (s.equivFin.symm i).1.2.1)
      (fun i => Sieve.le_generate _ _ _ (s.equivFin.symm i).1.2.2) fun t => ?_
    obtain ⟨a, ha, x, -, hx⟩ := Set.mem_iUnion₂.1 (hV ▸ Set.mem_univ t)
    obtain ⟨i, hi⟩ := s.equivFin.symm.surjective ⟨a, ha⟩
    refine ⟨i, ?_⟩
    rw [hi]
    exact ⟨x, hx⟩
  · obtain ⟨ι, _, X, g, hg, hs⟩ := exists_finite_of_mem_vTopology hS
    refine (proEtaleTopology (perfdData K)).superset_covering ?_
      (Precoverage.generate_mem_toGrothendieck (R := Presieve.ofArrows X g) ⟨?_, ?_⟩)
    · rintro _ _ ⟨_, a, _, ⟨i⟩, rfl⟩
      exact S.downward_closed (hg i) a
    · exact fun _ f _ => isProEtale f
    · intro U hU hU'
      have hU'' : IsClosed (X := T) U := IsCompact.isClosed (show IsCompact (X := T) U from hU')
      have := Fintype.ofFinite ι
      classical
      let a (i : ι) : Σ Z : Profinite.{0}, {f : Z ⟶ T // Presieve.ofArrows X g f} :=
        ⟨X i, g i, ⟨i⟩⟩
      have hc (b : Σ Z : Profinite.{0}, {f : Z ⟶ T // Presieve.ofArrows X g f}) :
          Continuous b.2.1 := (ConcreteCategory.hom b.2.1).continuous
      refine ⟨Finset.univ.image a, fun b => b.2.1 ⁻¹' U, fun b _ => ⟨hU.preimage (hc b),
        (hU''.preimage (hc b)).isCompact⟩, subset_antisymm (fun t ht => ?_) ?_⟩
      · obtain ⟨i, x, rfl⟩ := hs t
        exact Set.mem_iUnion₂.2 ⟨a i, Finset.mem_image_of_mem _ (Finset.mem_univ i), x, ht, rfl⟩
      · exact Set.iUnion₂_subset fun b _ => Set.image_preimage_subset _ _

variable (K) in
/-- **Profinite sets are locally spatial diamonds.** -/
theorem isLocallySpatialDiamond_yoneda (Y : Profinite.{0}) :
    IsLocallySpatialDiamond (perfdData K) (yoneda.obj Y) := by
  have h := (isSheaf_iff_isSheaf_of_type _ _).1 (isSheaf_yoneda (K := K) Y)
  refine ⟨isDiamond_yoneda _ trivial .id (proEtaleTopology_eq K ▸ h), isSheaf_yoneda Y, {⊤}, ?_, by
    rw [sSup_singleton]
    exact top_le_iff.1 (Subfunctor.le_sheafify _ _)⟩
  rintro _ rfl
  have : IsIso (⊤ : Subfunctor (yoneda.obj Y)).ι := inferInstance
  exact ⟨fun _ _ => ⟨Set.univ, isOpen_univ, fun _ _ => iff_of_true trivial (Set.subset_univ _)⟩,
    isSpatial_of_iso (asIso (⊤ : Subfunctor (yoneda.obj Y)).ι).symm⟩

end ComplementaryLemmas.ProfiniteVSite
