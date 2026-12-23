/-
Profinite sets are spatial and proper over the point.
-/
import Canon.AlgebraicGeometry.Perfectoid.VSheaf.Morphism
import Canon.Lemmas.ComplementaryLemmas.ProfiniteVSite
import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Pullbacks
import Mathlib.CategoryTheory.Limits.Types.Pullbacks

/-!
# Profinite sets are spatial and proper over the point

On the v-site of profinite sets over a topological ring, the sheaf of a profinite set is spatial,
and it is proper over the point.

## Main results

* `ComplementaryLemmas.ProfiniteVSite.isSpatial_of_iso`
* `ComplementaryLemmas.ProfiniteVSite.isProper_yoneda`
* `ComplementaryLemmas.ProfiniteVSite.isSpatial_pullback`
-/

open CategoryTheory Opposite Limits Topology AlgebraicGeometry.Perfectoid PerfdData

namespace ComplementaryLemmas.ProfiniteVSite

/-- The point. -/
abbrev pt : Profinite.{0}ᵒᵖ ⥤ Type := (Functor.const _).obj PUnit

/-- Two sections of a fibre product with the same projections are equal. -/
theorem pullback_ext {G H F : Profinite.{0}ᵒᵖ ⥤ Type} {a : G ⟶ F} {b : H ⟶ F} {T : Profinite.{0}ᵒᵖ}
    {z z' : (pullback a b).obj T} (h₁ : (pullback.fst a b).app T z = (pullback.fst a b).app T z')
    (h₂ : (pullback.snd a b).app T z = (pullback.snd a b).app T z') : z = z' := by
  have e₁ : ∀ w, ((Types.pullbackIsoPullback (a.app T) (b.app T)).hom
      ((pullbackObjIso a b T).hom w)).1.1 = (pullback.fst a b).app T w := fun w ↦ by
    rw [Types.pullbackIsoPullback_hom_fst, ← pullbackObjIso_hom_comp_fst a b T]; rfl
  have e₂ : ∀ w, ((Types.pullbackIsoPullback (a.app T) (b.app T)).hom
      ((pullbackObjIso a b T).hom w)).1.2 = (pullback.snd a b).app T w := fun w ↦ by
    rw [Types.pullbackIsoPullback_hom_snd, ← pullbackObjIso_hom_comp_snd a b T]; rfl
  apply (pullbackObjIso a b T).toEquiv.injective
  apply (Types.pullbackIsoPullback (a.app T) (b.app T)).toEquiv.injective
  exact Subtype.ext (Prod.ext ((e₁ z).trans (h₁.trans (e₁ z').symm))
    ((e₂ z).trans (h₂.trans (e₂ z').symm)))

variable {K : Type} [TopologicalSpace K] [CommRing K] [IsTopologicalRing K]

/-- A presheaf that is covered by finitely many profinite sets is quasicompact. -/
theorem isQuasiCompact_of_jointlyCovers {F : Profinite.{0}ᵒᵖ ⥤ Type} {κ : Type*} [Finite κ]
    {X : κ → Profinite.{0}} {x : ∀ k, F.obj (op (X k))}
    (hx : (perfdData K).JointlyCovers F X x) : (perfdData K).IsQuasiCompact F := by
  intro ι Y y hy
  choose κ' hκ' Z g hg hs using fun k ↦ exists_finite_of_mem_vTopology (hy (X k) (x k))
  choose W a b hb hab using hg
  choose i c hc using hb
  classical
  have := Fintype.ofFinite (Σ k, κ' k)
  let t := Finset.univ.image fun j : Σ k, κ' k ↦ i j.1 j.2
  refine ⟨t, fun T s ↦ (perfdData K).vTopology.transitive (hx T s) _ ?_⟩
  rintro T' _ ⟨V, d, e, ⟨k, f, hf⟩, rfl⟩
  refine (perfdData K).vTopology.superset_covering ?_ ((perfdData K).vTopology.pullback_stable
    (d ≫ f) (mem_vTopology_of_finite (g k) (R := Sieve.generate fun T' g ↦
      ∃ (j : t) (h : T' ⟶ Y j), F.map h.op (y j) = F.map g.op (x k)) (fun l ↦ ⟨W k l, a k l, b k l,
        ⟨⟨i k l, Finset.mem_image_of_mem _ (Finset.mem_univ (⟨k, l⟩ : Σ k, κ' k))⟩, c k l, hc k l⟩,
          hab k l⟩) (hs k)))
  rintro U u ⟨V', d', e', ⟨j, f', hf'⟩, hd⟩
  refine ⟨U, 𝟙 _, u ≫ d ≫ e, ⟨j, d' ≫ f', ?_⟩, Category.id_comp _⟩
  rw [op_comp, Functor.map_comp_apply, hf', ← Functor.map_comp_apply, ← op_comp, hd,
    ← Category.assoc, op_comp, Functor.map_comp_apply, hf, ← Functor.map_comp_apply, ← op_comp,
    Category.assoc]

/-- A quasicompact presheaf is covered by finitely many profinite sets. -/
theorem exists_jointlyCovers {F : Profinite.{0}ᵒᵖ ⥤ Type} (hF : (perfdData K).IsQuasiCompact F) :
    ∃ (κ : Type 1) (_ : Finite κ) (X : κ → Profinite.{0}) (x : ∀ k, F.obj (op (X k))),
      (perfdData K).JointlyCovers F X x := by
  obtain ⟨t, ht⟩ := hF (Σ X : Profinite.{0}, F.obj (op X)) (fun i ↦ i.1) (fun i ↦ i.2) fun T x ↦
    (perfdData K).vTopology.superset_covering (fun U u _ ↦
      ⟨U, 𝟙 _, u, ⟨⟨T, x⟩, u, rfl⟩, Category.id_comp _⟩) ((perfdData K).vTopology.top_mem T)
  exact ⟨t, inferInstance, _, _, ht⟩

/-- The presheaf of a profinite set is a sheaf. -/
theorem isSheaf_yoneda (Y : Profinite.{0}) :
    Presheaf.IsSheaf (perfdData K).vTopology (yoneda.obj Y) := by
  rw [isSheaf_iff_isSheaf_of_type]
  intro T R hR x hx
  obtain ⟨κ, _, X, g, hg, hs⟩ := exists_finite_of_mem_vTopology hR
  have hp (t : T) : R (point t) := by
    obtain ⟨i, u, rfl⟩ := hs t
    have h : point (g i u) = point u ≫ g i := rfl
    rw [h]
    exact R.downward_closed (hg i) _
  let y {W : Profinite.{0}} (f : W ⟶ T) (hf : R f) : W ⟶ Y := x f hf
  have key {W : Profinite.{0}} (f : W ⟶ T) (hf : R f) (w : W) :
      y (point (f w)) (hp (f w)) PUnit.unit = y f hf w :=
    congrArg (fun u : Profinite.of PUnit.{1} ⟶ Y ↦ u PUnit.unit)
      (hx (𝟙 _) (point w) (hp (f w)) hf rfl)
  let h : T → Y := fun t ↦ y (point t) (hp t) PUnit.unit
  have hh : Continuous h := by
    have hc : Continuous fun z : Σ i, X i ↦ g z.1 z.2 :=
      continuous_sigma fun i ↦ (ConcreteCategory.hom (g i)).continuous
    refine (hc.isClosedMap.isQuotientMap hc fun t ↦ ?_).continuous_iff.mpr
      (continuous_sigma fun i ↦ ?_)
    · obtain ⟨i, u, hu⟩ := hs t
      exact ⟨⟨i, u⟩, hu⟩
    · exact (ConcreteCategory.hom (y (g i) (hg i))).continuous.congr fun u ↦ (key _ _ u).symm
  refine ⟨CompHausLike.ofHom _ ⟨h, hh⟩, fun W f hf ↦ ?_, fun a ha ↦ ?_⟩
  · exact ConcreteCategory.hom_ext (C := Profinite) _ _ fun w ↦ key f hf w
  · exact ConcreteCategory.hom_ext (C := Profinite) _ _ fun t ↦
      congrArg (fun u : Profinite.of PUnit.{1} ⟶ Y ↦ u PUnit.unit) (ha (point t) (hp t))

/-- Two sections with the same image give a section of the fibre product. -/
theorem exists_pullback_section {G H F : Profinite.{0}ᵒᵖ ⥤ Type} {a : G ⟶ F} {b : H ⟶ F}
    {T : Profinite.{0}ᵒᵖ} {g : G.obj T} {h : H.obj T} (e : a.app T g = b.app T h) :
    ∃ z : (pullback a b).obj T, (pullback.fst a b).app T z = g ∧
      (pullback.snd a b).app T z = h := by
  refine ⟨(pullbackObjIso a b T).inv ((Types.pullbackIsoPullback _ _).inv ⟨(g, h), e⟩), ?_, ?_⟩
  · rw [← ConcreteCategory.comp_apply, pullbackObjIso_inv_comp_fst, ← ConcreteCategory.comp_apply,
      Types.pullbackIsoPullback_inv_fst]
    rfl
  · rw [← ConcreteCategory.comp_apply, pullbackObjIso_inv_comp_snd, ← ConcreteCategory.comp_apply,
      Types.pullbackIsoPullback_inv_snd]
    rfl

/-- The two sections of a section of the fibre product have the same image. -/
theorem app_fst_eq {G H F : Profinite.{0}ᵒᵖ ⥤ Type} {a : G ⟶ F} {b : H ⟶ F}
    {T : Profinite.{0}ᵒᵖ} (z : (pullback a b).obj T) :
    a.app T ((pullback.fst a b).app T z) = b.app T ((pullback.snd a b).app T z) := by
  rw [← NatTrans.comp_app_apply, pullback.condition, NatTrans.comp_app_apply]

/-- A map in the sieve generated by the maps over which a section comes from a family. -/
theorem exists_of_generate {F : Profinite.{0}ᵒᵖ ⥤ Type} {κ : Type*} {X : κ → Profinite.{0}}
    {x : ∀ k, F.obj (op (X k))} {T U : Profinite.{0}} {s : F.obj (op T)} {f : U ⟶ T}
    (h : Sieve.generate (fun ⦃T' : Profinite.{0}⦄ (g : T' ⟶ T) ↦
      ∃ (k : κ) (h : T' ⟶ X k), F.map h.op (x k) = F.map g.op s) f) :
    ∃ (k : κ) (h : U ⟶ X k), F.map h.op (x k) = F.map f.op s := by
  obtain ⟨V, c, f', ⟨k, h, hh⟩, rfl⟩ := h
  refine ⟨k, c ≫ h, ?_⟩
  rw [op_comp, Functor.map_comp_apply, hh, ← Functor.map_comp_apply, ← op_comp]

/-- Over a presheaf that embeds into a profinite set, fibre products of quasicompact presheaves are
quasicompact. -/
theorem isQuasiCompact_pullback {G H F : Profinite.{0}ᵒᵖ ⥤ Type} {Z : Profinite.{0}}
    (m : F ⟶ yoneda.obj Z) (hm : ∀ T, Function.Injective (m.app T)) (a : G ⟶ F) (b : H ⟶ F)
    (hG : (perfdData K).IsQuasiCompact G) (hH : (perfdData K).IsQuasiCompact H) :
    (perfdData K).IsQuasiCompact (pullback a b) := by
  obtain ⟨κ, _, X, x, hx⟩ := exists_jointlyCovers hG
  obtain ⟨μ, _, Y, y, hy⟩ := exists_jointlyCovers hH
  let u (k : κ) : X k ⟶ Z := m.app _ (a.app _ (x k))
  let v (l : μ) : Y l ⟶ Z := m.app _ (b.app _ (y l))
  let E (i : κ × μ) : Set (X i.1 × Y i.2) := {p | u i.1 p.1 = v i.2 p.2}
  have (i : κ × μ) : CompactSpace (E i) := isCompact_iff_compactSpace.1 (isClosed_eq
    ((ConcreteCategory.hom (u i.1)).continuous.comp continuous_fst)
      ((ConcreteCategory.hom (v i.2)).continuous.comp continuous_snd)).isCompact
  let p (i : κ × μ) : Profinite.of (E i) ⟶ X i.1 :=
    CompHausLike.ofHom _ ⟨fun e ↦ e.1.1, continuous_fst.comp continuous_subtype_val⟩
  let q (i : κ × μ) : Profinite.of (E i) ⟶ Y i.2 :=
    CompHausLike.ofHom _ ⟨fun e ↦ e.1.2, continuous_snd.comp continuous_subtype_val⟩
  have hpq (i : κ × μ) : a.app _ (G.map (p i).op (x i.1)) = b.app _ (H.map (q i).op (y i.2)) := by
    apply hm
    rw [NatTrans.naturality_apply, NatTrans.naturality_apply, NatTrans.naturality_apply,
      NatTrans.naturality_apply]
    exact ConcreteCategory.hom_ext (C := Profinite) _ _ fun e ↦ e.2
  choose z hz hz' using fun i ↦ exists_pullback_section (hpq i)
  refine isQuasiCompact_of_jointlyCovers (x := z) fun T s ↦
    (perfdData K).vTopology.superset_covering ?_
      ((perfdData K).vTopology.intersection_covering (hx T ((pullback.fst a b).app _ s))
        (hy T ((pullback.snd a b).app _ s)))
  rintro U f ⟨h₁, h₂⟩
  obtain ⟨k, c, hc⟩ := exists_of_generate h₁
  obtain ⟨l, d, hd⟩ := exists_of_generate h₂
  have hcd : c ≫ u k = d ≫ v l := by
    have h₃ : c ≫ u k = m.app _ (a.app _ (G.map c.op (x k))) := by
      rw [NatTrans.naturality_apply, NatTrans.naturality_apply]
      rfl
    have h₄ : d ≫ v l = m.app _ (b.app _ (H.map d.op (y l))) := by
      rw [NatTrans.naturality_apply, NatTrans.naturality_apply]
      rfl
    rw [h₃, h₄, hc, hd, NatTrans.naturality_apply, NatTrans.naturality_apply b, app_fst_eq]
  let w : U ⟶ Profinite.of (E (k, l)) := CompHausLike.ofHom _
    ⟨fun t ↦ ⟨(c t, d t), congrArg (fun φ : U ⟶ Z ↦ φ t) hcd⟩,
      ((ConcreteCategory.hom c).continuous.prodMk (ConcreteCategory.hom d).continuous).subtype_mk _⟩
  refine ⟨U, 𝟙 _, f, ⟨(k, l), w, pullback_ext ?_ ?_⟩, Category.id_comp _⟩
  · rw [NatTrans.naturality_apply, hz, ← Functor.map_comp_apply, ← op_comp,
      NatTrans.naturality_apply]
    exact hc
  · rw [NatTrans.naturality_apply, hz', ← Functor.map_comp_apply, ← op_comp,
      NatTrans.naturality_apply]
    exact hd

/-- A monomorphism from a profinite set identifies no points. -/
theorem exists_leftInverse_quotMk {F : Profinite.{0}ᵒᵖ ⥤ Type} {X : Profinite.{0}}
    {f : yoneda.obj X ⟶ F} (hf : ∀ T, Function.Injective (f.app T)) :
    ∃ g : (perfdData K).UnderlyingSpace f → (perfdData K).space.obj X,
      Continuous g ∧ Function.LeftInverse g (Quot.mk _) := by
  have h (x y) (h : (perfdData K).presentationRel f x y) : x = y := by
    obtain ⟨T, t, a, b, hab, rfl, rfl⟩ := h
    rw [hf _ hab]
  exact ⟨Quot.lift id h, continuous_quot_lift h continuous_id, fun x ↦ rfl⟩

section Values

variable {F : Profinite.{0}ᵒᵖ ⥤ Type} {Z : Profinite.{0}} (m : F ⟶ yoneda.obj Z)

/-- The map to `Z` of a section of a presheaf over `Z`. -/
def toMap {T : Profinite.{0}} (s : F.obj (op T)) : T ⟶ Z :=
  m.app _ s

/-- The map of a restricted section. -/
theorem toMap_map {T T' : Profinite.{0}} (g : T' ⟶ T) (s : F.obj (op T)) :
    toMap m (F.map g.op s) = g ≫ toMap m s :=
  NatTrans.naturality_apply m g.op s

/-- The sections with values in a subset of `Z`. -/
def valuesIn (A : Set Z) : Subfunctor F where
  obj T := {s | ∀ t : T.unop, toMap m s t ∈ A}
  map {T T'} f s hs t := by
    have h : toMap m (F.map f s) = f.unop ≫ toMap m s := toMap_map m f.unop s
    rw [h]
    exact hs (f.unop t)

/-- The sections with values in an open subset form an open subpresheaf. -/
theorem isOpenSubfunctor_valuesIn {A : Set Z} (hA : IsOpen A) :
    (perfdData K).IsOpenSubfunctor (valuesIn m A) := fun T s ↦
  ⟨toMap m s ⁻¹' A, hA.preimage (ConcreteCategory.hom (toMap m s)).continuous, fun T' g ↦ by
    refine Iff.trans ?_ Set.range_subset_iff.symm
    exact forall_congr' fun t ↦ iff_of_eq (congrArg (fun φ : T' ⟶ Z ↦ φ t ∈ A) (toMap_map m g s))⟩

end Values

/-- A presheaf that is isomorphic to a profinite set is spatial. -/
theorem isSpatial_of_iso {F : Profinite.{0}ᵒᵖ ⥤ Type} {Z : Profinite.{0}} (e : yoneda.obj Z ≅ F) :
    (perfdData K).IsSpatial F := by
  have h₁ {T} (s : F.obj T) : e.hom.app T (e.inv.app T s) = s := by
    rw [← NatTrans.comp_app_apply, e.inv_hom_id]
    rfl
  have h₂ {T} (s : (yoneda.obj Z).obj T) : e.inv.app T (e.hom.app T s) = s := by
    rw [← NatTrans.comp_app_apply, e.hom_inv_id]
    rfl
  obtain ⟨g, -, hg⟩ := exists_leftInverse_quotMk (K := K) (f := e.hom) fun T ↦
    Function.LeftInverse.injective (h₂ (T := T))
  refine ⟨(Presheaf.isSheaf_of_iso_iff e).mp (isSheaf_yoneda Z),
    isQuasiCompact_of_forall_exists (e.hom.app _ (𝟙 Z)) fun T s ↦ ⟨e.inv.app _ s, ?_⟩,
    fun G H a b ↦ isQuasiCompact_pullback e.inv (fun T ↦ Function.LeftInverse.injective h₁) a b,
    Z, e.hom, inferInstance, TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ ?_⟩
  · have h : (show T ⟶ Z from e.inv.app _ s) ≫ 𝟙 Z = e.inv.app _ s := Category.comp_id _
    exact (NatTrans.naturality_apply e.hom _ _).symm.trans ((congrArg _ h).trans (h₁ s))
  · rintro _ ⟨G, hG, -, rfl⟩
    obtain ⟨U, hU, h⟩ := hG Z (e.hom.app _ (𝟙 Z))
    have h' {T : Profinite.{0}} (g : T ⟶ Z) : e.hom.app (op T) g ∈ G.obj (op T) ↔
        Set.range ((perfdData K).space.map g) ⊆ U := by
      rw [← h T g, ← NatTrans.naturality_apply]
      exact iff_of_eq (congrArg _ (congrArg _ (Category.comp_id g).symm))
    refine isQuotientMap_quot_mk.isOpen_preimage.mp ?_
    rw [Set.preimage_image_eq _ hg.injective]
    convert hU using 1
    ext z
    constructor
    · rintro ⟨T, t, g, rfl, hg⟩
      exact (h' g).mp hg ⟨t, rfl⟩
    · exact fun hz ↦ ⟨Profinite.of PUnit, PUnit.unit, point z, rfl,
        (h' _).mpr (Set.range_subset_iff.mpr fun _ ↦ hz)⟩
  · intro q u hq hu
    induction q using Quot.ind with | mk p => ?_
    have hu' : IsOpen (X := Z) {z | Quot.mk _ z ∈ u} := hu.preimage continuous_quot_mk
    obtain ⟨V, hV, hp, hVu⟩ := compact_exists_isClopen_in_isOpen hu' hq
    have := isCompact_iff_compactSpace.1 hV.1.isCompact
    let i : Profinite.of V ⟶ Z := CompHausLike.ofHom _ ⟨Subtype.val, continuous_subtype_val⟩
    have hm {T : Profinite.{0}} (g : T ⟶ Z) : toMap e.inv (e.hom.app (op T) g) = g :=
      h₂ (T := op T) g
    refine ⟨_, ⟨valuesIn e.inv V, isOpenSubfunctor_valuesIn e.inv hV.2,
      isQuasiCompact_of_forall_exists (X := Profinite.of V) ⟨e.hom.app _ i, fun t ↦ ?_⟩
        fun T s ↦ ?_, rfl⟩, ?_, ?_⟩
    · rw [hm]
      exact t.2
    · let l : T ⟶ Profinite.of V := CompHausLike.ofHom _ ⟨fun t ↦ ⟨toMap e.inv s.1 t, s.2 t⟩,
        (ConcreteCategory.hom (toMap e.inv s.1)).continuous.subtype_mk _⟩
      have hl : l ≫ i = toMap e.inv s.1 := rfl
      have h : F.map l.op (e.hom.app _ i) = s.1 :=
        (NatTrans.naturality_apply e.hom l.op i).symm.trans ((congrArg _ hl).trans (h₁ s.1))
      exact ⟨l, Subtype.ext h⟩
    · refine ⟨p, ⟨Profinite.of PUnit, PUnit.unit, point p, rfl, fun t ↦ ?_⟩, rfl⟩
      rw [hm]
      exact hp
    · rintro _ ⟨_, ⟨T, t, g, rfl, hg⟩, rfl⟩
      have := hg t
      rw [hm] at this
      exact hVu this

/-- The first section of a map to a fibre product. -/
theorem fst_lift_app {E G H F : Profinite.{0}ᵒᵖ ⥤ Type} {a : G ⟶ F} {b : H ⟶ F} {p : E ⟶ G}
    {q : E ⟶ H} (h : p ≫ a = q ≫ b) {T : Profinite.{0}ᵒᵖ} (z : E.obj T) :
    (pullback.fst a b).app T ((pullback.lift p q h).app T z) = p.app T z := by
  rw [← NatTrans.comp_app_apply, pullback.lift_fst]

/-- The second section of a map to a fibre product. -/
theorem snd_lift_app {E G H F : Profinite.{0}ᵒᵖ ⥤ Type} {a : G ⟶ F} {b : H ⟶ F} {p : E ⟶ G}
    {q : E ⟶ H} (h : p ≫ a = q ≫ b) {T : Profinite.{0}ᵒᵖ} (z : E.obj T) :
    (pullback.snd a b).app T ((pullback.lift p q h).app T z) = q.app T z := by
  rw [← NatTrans.comp_app_apply, pullback.lift_snd]

section Product

variable (Y T : Profinite.{0})

/-- The product of two profinite sets. -/
abbrev prod : Profinite.{0} := Profinite.of (Y × T)

/-- The first projection. -/
abbrev prodFst : prod Y T ⟶ Y := CompHausLike.ofHom _ ⟨Prod.fst, continuous_fst⟩

/-- The second projection. -/
abbrev prodSnd : prod Y T ⟶ T := CompHausLike.ofHom _ ⟨Prod.snd, continuous_snd⟩

variable {Y T}

/-- The map to a product given by two maps. -/
abbrev prodLift {W : Profinite.{0}} (a : W ⟶ Y) (b : W ⟶ T) : W ⟶ prod Y T :=
  CompHausLike.ofHom _ ⟨fun w ↦ (a w, b w),
    (ConcreteCategory.hom a).continuous.prodMk (ConcreteCategory.hom b).continuous⟩

/-- The map from the product of two profinite sets to their fibre product over the point. -/
noncomputable def ofProd (f : yoneda.obj Y ⟶ pt) (s : yoneda.obj T ⟶ pt) :
    yoneda.obj (prod Y T) ⟶ pullback f s :=
  pullback.lift (yoneda.map (prodFst Y T)) (yoneda.map (prodSnd Y T)) rfl

/-- The first section of a map to the product. -/
theorem fst_ofProd (f : yoneda.obj Y ⟶ pt) (s : yoneda.obj T ⟶ pt) {U : Profinite.{0}}
    (z : U ⟶ prod Y T) :
    (pullback.fst f s).app (op U) ((ofProd f s).app (op U) z) = z ≫ prodFst Y T :=
  fst_lift_app (a := f) (b := s) (p := yoneda.map (prodFst Y T)) (q := yoneda.map (prodSnd Y T))
    rfl z

/-- The second section of a map to the product. -/
theorem snd_ofProd (f : yoneda.obj Y ⟶ pt) (s : yoneda.obj T ⟶ pt) {U : Profinite.{0}}
    (z : U ⟶ prod Y T) :
    (pullback.snd f s).app (op U) ((ofProd f s).app (op U) z) = z ≫ prodSnd Y T :=
  snd_lift_app (a := f) (b := s) (p := yoneda.map (prodFst Y T)) (q := yoneda.map (prodSnd Y T))
    rfl z

/-- The map from the fibre product over the point to the product. -/
noncomputable def toProd (f : yoneda.obj Y ⟶ pt) (s : yoneda.obj T ⟶ pt) :
    pullback f s ⟶ yoneda.obj (prod Y T) where
  app U := TypeCat.ofHom fun z ↦ prodLift ((pullback.fst f s).app U z) ((pullback.snd f s).app U z)

/-- The product of two profinite sets is their fibre product over the point. -/
noncomputable def prodIso (f : yoneda.obj Y ⟶ pt) (s : yoneda.obj T ⟶ pt) :
    yoneda.obj (prod Y T) ≅ pullback f s where
  hom := ofProd f s
  inv := toProd f s
  hom_inv_id := NatTrans.ext <| funext fun U ↦ ConcreteCategory.hom_ext _ _ fun z ↦ by
    change prodLift ((pullback.fst f s).app U ((ofProd f s).app U z))
      ((pullback.snd f s).app U ((ofProd f s).app U z)) = z
    rw [fst_ofProd, snd_ofProd]
    rfl
  inv_hom_id := NatTrans.ext <| funext fun U ↦ ConcreteCategory.hom_ext _ _ fun z ↦
    pullback_ext (fst_lift_app _ ((toProd f s).app U z)) (snd_lift_app _ ((toProd f s).app U z))

/-- The fibre product of two profinite sets over the point is spatial. -/
theorem isSpatial_pullback (f : yoneda.obj Y ⟶ pt) (s : yoneda.obj T ⟶ pt) :
    (perfdData K).IsSpatial (pullback f s) :=
  isSpatial_of_iso (prodIso f s)

end Product

/-- Profinite sets are separated over the point. -/
theorem isSeparated_yoneda {Y : Profinite.{0}} (f : yoneda.obj Y ⟶ pt) :
    (perfdData K).IsSeparated f := by
  have h₁ {T} (c : (yoneda.obj Y).obj T) :
      (pullback.fst f f).app T ((pullback.diagonal f).app T c) = c := by
    rw [← NatTrans.comp_app_apply, pullback.diagonal_fst]
    rfl
  have h₂ {T} (c : (yoneda.obj Y).obj T) :
      (pullback.snd f f).app T ((pullback.diagonal f).app T c) = c := by
    rw [← NatTrans.comp_app_apply, pullback.diagonal_snd]
    rfl
  refine ⟨fun X s h ↦ isQuasiCompact_pullback (prodIso f f).inv
    (fun T ↦ ((prodIso f f).symm.app T).toEquiv.injective) _ _
      (isSpatial_of_iso (Iso.refl _)).2.1 h, fun T a b h ↦ ?_, Y, 𝟙 _, prod Y Y,
        (prodIso f f).hom, inferInstance, inferInstance, Quot.lift (fun y ↦ Quot.mk _ (y, y)) ?_,
          fun W w a b h ↦ ?_, ?_⟩
  · rw [← h₁ a, h, h₁]
  · rintro _ _ ⟨T, t, a, b, hab, rfl, rfl⟩
    obtain rfl : a = b := hab
    rfl
  · have h : (pullback.diagonal f).app (op W) a = (ofProd f f).app (op W) b := h
    have ha₁ : a = b ≫ prodFst Y Y := (h₁ a).symm.trans ((congrArg _ h).trans (fst_ofProd f f b))
    have ha₂ : a = b ≫ prodSnd Y Y := (h₂ a).symm.trans ((congrArg _ h).trans (snd_ofProd f f b))
    exact congrArg (Quot.mk _) (Prod.ext (congrArg (fun φ : W ⟶ Y ↦ φ w) ha₁)
      (congrArg (fun φ : W ⟶ Y ↦ φ w) ha₂))
  · obtain ⟨q, hq, hq'⟩ := exists_leftInverse_quotMk (K := K) (f := (prodIso f f).hom)
      fun T ↦ ((prodIso f f).app T).toEquiv.injective
    have : T2Space ((perfdData K).space.obj (prod Y Y)) := inferInstanceAs (T2Space (Y × Y))
    have : CompactSpace ((perfdData K).space.obj Y) := inferInstanceAs (CompactSpace Y)
    have : T2Space ((perfdData K).UnderlyingSpace (prodIso f f).hom) :=
      .of_injective_continuous (hq'.rightInverse_of_surjective Quot.mk_surjective).injective hq
    have hd : Continuous fun y : Y ↦ (y, y) := continuous_id.prodMk continuous_id
    have hc : Continuous fun y : Y ↦
        Quot.mk ((perfdData K).presentationRel (prodIso f f).hom) (y, y) :=
      continuous_quot_mk.comp hd
    refine .of_continuous_injective_isClosedMap (continuous_quot_lift _ hc) ?_
      (continuous_quot_lift _ hc).isClosedMap
    rintro ⟨x⟩ ⟨y⟩ h
    have h' : (x, x) = (y, y) := (hq' (x, x)).symm.trans ((congrArg q h).trans (hq' (y, y)))
    exact congrArg (fun p : Y × Y ↦ Quot.mk _ p.1) h'

/-- Profinite sets are universally closed over the point. -/
theorem isUniversallyClosed_yoneda {Y : Profinite.{0}} (f : yoneda.obj Y ⟶ pt) :
    (perfdData K).IsUniversallyClosed f := by
  intro F g _ X x hx
  let y : yoneda.obj (prod Y X) ⟶ pullback f g :=
    pullback.lift (yoneda.map (prodFst Y X)) (yoneda.map (prodSnd Y X) ≫ x) rfl
  have hy₁ {T : Profinite.{0}} (a : T ⟶ prod Y X) :
      (pullback.fst f g).app (op T) (y.app (op T) a) = a ≫ prodFst Y X :=
    fst_lift_app (a := f) (b := g) (p := yoneda.map (prodFst Y X)) rfl a
  have hy₂ {T : Profinite.{0}} (a : T ⟶ prod Y X) :
      (pullback.snd f g).app (op T) (y.app (op T) a) = x.app (op T) (a ≫ prodSnd Y X) :=
    snd_lift_app (a := f) (b := g) (p := yoneda.map (prodFst Y X))
      (q := yoneda.map (prodSnd Y X) ≫ x) rfl a
  refine ⟨prod Y X, y, ⟨fun {U} z ↦ (perfdData K).vTopology.superset_covering ?_
    (hx.imageSieve_mem ((pullback.snd f g).app _ z))⟩, Quot.lift (fun p ↦ Quot.mk _ p.2) ?_,
      fun W w a b h ↦ ?_, fun C hC ↦ ?_⟩
  · rintro V h ⟨w, hw⟩
    exact ⟨prodLift (h ≫ (pullback.fst f g).app _ z) w, pullback_ext
      ((hy₁ _).trans (NatTrans.naturality_apply (pullback.fst f g) h.op z).symm)
        ((hy₂ _).trans (hw.trans (NatTrans.naturality_apply (pullback.snd f g) h.op z).symm))⟩
  · rintro _ _ ⟨T, t, a, b, hab, rfl, rfl⟩
    refine Quot.sound ⟨T, t, a ≫ prodSnd Y X, b ≫ prodSnd Y X, ?_, rfl, rfl⟩
    exact (hy₂ a).symm.trans ((congrArg _ hab).trans (hy₂ b))
  · exact Quot.sound ⟨W, w, a ≫ prodSnd Y X, b, (hy₂ a).symm.trans h, rfl, rfl⟩
  · refine isQuotientMap_quot_mk.isClosed_preimage.mp ?_
    have h₁ (c : Y) (p q) (h : (perfdData K).presentationRel x p q) :
        Quot.mk ((perfdData K).presentationRel y) (c, p) = Quot.mk _ (c, q) := by
      obtain ⟨T, t, a, b, hab, rfl, rfl⟩ := h
      let d : T ⟶ Y := CompHausLike.ofHom _ (ContinuousMap.const _ c)
      exact Quot.sound ⟨T, t, prodLift d a, prodLift d b, pullback_ext
        ((hy₁ (prodLift d a)).trans (hy₁ (prodLift d b)).symm)
          ((hy₂ (prodLift d a)).trans (hab.trans (hy₂ (prodLift d b)).symm)), rfl, rfl⟩
    have h₂ : IsClosed (X := Y × X) (Quot.mk ((perfdData K).presentationRel y) ⁻¹' C) :=
      hC.preimage continuous_quot_mk
    have h₃ (φ : (perfdData K).UnderlyingSpace y → (perfdData K).UnderlyingSpace x)
        (hφ : ∀ p, φ (Quot.mk _ p) = Quot.mk _ p.2) : Quot.mk _ ⁻¹' (φ '' C) =
          Prod.snd '' (Quot.mk ((perfdData K).presentationRel y) ⁻¹' C) := by
      ext p
      constructor
      · rintro ⟨⟨c, q⟩, hq, h⟩
        refine ⟨(c, p), ?_, rfl⟩
        have h₄ : Quot.mk _ q = Quot.mk _ p := (hφ (c, q)).symm.trans h
        exact (congrArg (· ∈ C) (congrArg (Quot.lift (fun p ↦ Quot.mk _ (c, p)) (h₁ c)) h₄)).mp hq
      · rintro ⟨⟨c, p⟩, hp, rfl⟩
        exact ⟨_, hp, hφ _⟩
    rw [h₃ _ fun p ↦ rfl]
    exact isClosedMap_snd_of_compactSpace _ h₂

/-- Profinite sets are proper over the point. -/
theorem isProper_yoneda {Y : Profinite.{0}} (f : yoneda.obj Y ⟶ pt) : (perfdData K).IsProper f :=
  ⟨fun _ s _ ↦ (isSpatial_pullback f s).2.1, isSeparated_yoneda f, isUniversallyClosed_yoneda f⟩

end ComplementaryLemmas.ProfiniteVSite
