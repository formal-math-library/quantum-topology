/-
Derived direct images of complexes with local conditions.
-/
import Canon.Lemmas.DeligneWeight.Comparison.Fine
import Canon.Lemmas.DeligneWeight.Comparison.Germs
import Canon.Lemmas.DeligneWeight.Comparison.PullBack
import Mathlib.Topology.EMetricSpace.Paracompact
import Mathlib.Topology.Metrizable.Uniformity

/-!
# Derived direct images

Let `j : U → X` be a continuous map and `F` a complex with local conditions on `U`.  Its derived
direct image on `X` is the Čech complex of `F`, with the conditions on the points of `j ⁻¹ V` over
the subset `V` of `X`.  Local quasi-isomorphisms on `U` give local quasi-isomorphisms of the derived
direct images.  If `F` is fine on the sets `j ⁻¹ V` for small `V`, its direct image has the same
cohomology near the points of `X`.

## Main definitions

* `FurtherNotions.DeligneWeight.LocalComplex.restrict F C`: the restriction to a subset `C`.
* `FurtherNotions.DeligneWeight.LocalComplex.pushforward j F`: the direct image.
* `FurtherNotions.DeligneWeight.LocalComplex.directImage j F`: the derived direct image.
* `FurtherNotions.DeligneWeight.LocalComplex.IsFineAlong F j`: the complex is fine on the preimages of
  small neighbourhoods.

## Main results

* `FurtherNotions.DeligneWeight.LocalComplex.Hom.IsLocalQuasiIso.directImage`: local quasi-isomorphisms
  give local quasi-isomorphisms of the derived direct images.
* `FurtherNotions.DeligneWeight.LocalComplex.IsFineAlong.isLocalQuasiIso_toDirectImage`: the direct
  image of a fine complex is its derived direct image.
-/

open Topology TopologicalSpace Set

noncomputable section

namespace FurtherNotions.DeligneWeight.LocalComplex

universe u u' v v'

section

variable {U : Type u} (F : LocalComplex.{u, v} U)

/-- The **restriction** of a complex with local conditions to a subset. -/
abbrev restrict (C : Set U) : LocalComplex.{u, v} C where
  A := F.A
  d := F.d
  P V := F.P (Subtype.val '' V)
  d_d := F.d_d
  anti h := F.anti (image_mono h)
  mono := F.mono
  d_mem := F.d_mem
  mem_empty h := by
    rw [image_empty] at h ⊢
    exact F.mem_empty h

/-- The elements of a complex with local conditions as elements of a restriction. -/
def toRestrict (C : Set U) : PullBack (Subtype.val : C → U) F (F.restrict C) where
  f := AddMonoidHom.id _
  f_d _ := rfl
  f_mem h := F.anti (image_preimage_subset _ _) h

variable {F} in
/-- A pull-back along a map of the spaces gives one of restrictions. -/
abbrev PullBack.restrict {U' : Type u} {G : LocalComplex.{u, v'} U'} {f : U' → U}
    (φ : PullBack f F G) {C : Set U} {C' : Set U'} (h : MapsTo f C' C) :
    PullBack (h.restrict f C' C) (F.restrict C) (G.restrict C') where
  f := φ.f
  f_d := φ.f_d
  f_mem ha := G.anti (by
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨_, hy, rfl⟩) (φ.f_mem ha)

/-- The **direct image** along a map `j`: the conditions over `V` are those over `j ⁻¹ V`. -/
abbrev pushforward {X : Type u'} (j : U → X) : LocalComplex.{u', v} X where
  A := F.A
  d := F.d
  P V := F.P (j ⁻¹' V)
  d_d := F.d_d
  anti h := F.anti (preimage_mono h)
  mono := F.mono
  d_mem := F.d_mem
  mem_empty := F.mem_empty

variable {F} in
/-- A pull-back along a map of the spaces gives one of the direct images. -/
abbrev PullBack.pushforward {U' : Type u} {G : LocalComplex.{u, v'} U'} {f : U' → U}
    (φ : PullBack f F G) {X X' : Type u'} {j : U → X} {j' : U' → X'} {g : X' → X}
    (h : ∀ y, g (j' y) = j (f y)) : PullBack g (F.pushforward j) (G.pushforward j') where
  f := φ.f
  f_d := φ.f_d
  f_mem {V _ _ _} ha := G.anti (fun y (hy : g (j' y) ∈ V) => by rwa [h] at hy) (φ.f_mem ha)

variable [TopologicalSpace U]

/-- The Čech cochains whose values at the points of `C` satisfy the conditions of the step `m` over
the intersections of `C` with neighbourhoods of these points. -/
def cechOn (C : Set U) (n m : ℤ) : AddSubgroup F.Cech :=
  ((F.restrict C).cechStep n m).comap (F.toRestrict C).cech

variable {F} in
/-- The pull-back of Čech cochains with conditions at the points of a subset. -/
theorem PullBack.cech_mem_cechOn {U' : Type u} [TopologicalSpace U'] {G : LocalComplex.{u, v'} U'}
    {f : U' → U} (φ : PullBack f F G) (hf : Continuous f) {C : Set U} {C' : Set U'}
    (h : MapsTo f C' C) {n m : ℤ} {w : F.Cech} (hw : w ∈ F.cechOn C n m) :
    φ.cech w ∈ G.cechOn C' n m :=
  ((φ.restrict h).cechHom (hf.restrict h)).map_mem hw

variable {F} in
theorem cechOn_anti {C C' : Set U} (h : C ⊆ C') {n m : ℤ} {w : F.Cech} (hw : w ∈ F.cechOn C' n m) :
    w ∈ F.cechOn C n m :=
  PullBack.cech_mem_cechOn (F := F) (f := id) ⟨.id _, fun _ => rfl, id⟩ continuous_id h hw

theorem mem_cechOn_empty {n m : ℤ} {w : F.Cech} : w ∈ F.cechOn ∅ n m :=
  ⟨fun _ => univ, fun _ => Filter.univ_mem, fun _ x => (x 0).2.elim⟩

/-- The **derived direct image** along a map `j`: the Čech complex with the conditions at the points
of `j ⁻¹ V`. -/
abbrev directImage {X : Type u'} (j : U → X) : LocalComplex.{u', max u v} X where
  A := F.Cech
  d := F.cechD
  P V := F.cechOn (j ⁻¹' V)
  d_d := F.cechD_cechD
  anti h _ _ _ := cechOn_anti (preimage_mono h)
  mono h _ hw := cechStep_mono h hw
  d_mem hw := by
    rw [cechOn, AddSubgroup.mem_comap, PullBack.cech_cechD]
    exact cechD_mem hw
  mem_empty _ _ := F.mem_cechOn_empty

variable {F} in
/-- A pull-back along a continuous map of the spaces gives one of the derived direct images. -/
abbrev PullBack.directImage {U' : Type u} [TopologicalSpace U'] {G : LocalComplex.{u, v'} U'}
    {f : U' → U} (φ : PullBack f F G) (hf : Continuous f) {X X' : Type u'} {j : U → X}
    {j' : U' → X'} {g : X' → X} (h : ∀ y, g (j' y) = j (f y)) :
    PullBack g (F.directImage j) (G.directImage j') where
  f := φ.cech
  f_d := φ.cech_cechD
  f_mem {V _ _ _} hw := φ.cech_mem_cechOn hf (fun y (hy : g (j' y) ∈ V) => by rwa [h] at hy) hw

end

section

variable {U : Type u} {F : LocalComplex.{u, v} U} {C : Set U}

open Classical in
/-- Each Čech cochain on a subset is the restriction of one. -/
theorem exists_cech_toRestrict (w : (F.restrict C).Cech) : ∃ v, (F.toRestrict C).cech v = w := by
  refine ⟨fun b x => if h : ∀ i, x i ∈ C then w b fun i => ⟨x i, h i⟩ else 0, ?_⟩
  funext b x
  exact dif_pos fun i => (x i).2

/-- The values of a map of complexes with local conditions on a restriction. -/
abbrev Hom.restrict {G : LocalComplex.{u, v'} U} (φ : F.Hom G) (C : Set U) :
    (F.restrict C).Hom (G.restrict C) where
  f := φ.f
  f_d := φ.f_d
  f_mem := φ.f_mem

variable [TopologicalSpace U]

/-- A local quasi-isomorphism is one on each open subset. -/
theorem Hom.IsLocalQuasiIso.restrict {G : LocalComplex.{u, v'} U} {φ : F.Hom G} {m : ℤ}
    (h : φ.IsLocalQuasiIso m) (hC : IsOpen C) : (φ.restrict C).IsLocalQuasiIso m := by
  intro x N hN n a ha hda
  obtain ⟨N', hN', c, hc, hac⟩ := h x _ (hC.isOpenEmbedding_subtypeVal.map_nhds_eq x ▸
    Filter.image_mem_map hN) n a ha hda
  have hsub : Subtype.val '' (Subtype.val ⁻¹' N' : Set C) ⊆ N' := image_preimage_subset _ _
  exact ⟨Subtype.val ⁻¹' N', continuousAt_subtype_val hN', c, φ.cone.anti hsub hc,
    φ.cone.anti hsub hac⟩

end

section

variable {U : Type u} [TopologicalSpace U] {F : LocalComplex.{u, v} U} {G : LocalComplex.{u, v'} U}
  {X : Type u'}

/-- The map of the derived direct images. -/
abbrev Hom.directImage (φ : F.Hom G) (j : U → X) : (F.directImage j).Hom (G.directImage j) where
  f := φ.cech
  f_d := φ.cech_cechD
  f_mem hw := (φ.restrict _).cech_mem hw

variable {φ : F.Hom G} {m k : ℤ} [TopologicalSpace X] {j : U → X}

/-- **Local quasi-isomorphisms give local quasi-isomorphisms of the derived direct images.** -/
theorem Hom.IsLocalQuasiIso.directImage [MetrizableSpace U] (h : φ.IsLocalQuasiIso m)
    (hF : ∀ V n, n < k → ∀ a ∈ F.P V n m, a ∈ F.P V n (m - 1))
    (hG : ∀ V n, n < k → ∀ a ∈ G.P V n m, a ∈ G.P V n (m - 1)) (hj : Continuous j) :
    (φ.directImage j).IsLocalQuasiIso m := by
  intro x N hN n p hp hdp
  have hC : IsOpen (j ⁻¹' interior N) := isOpen_interior.preimage hj
  have hCN : j ⁻¹' interior N ⊆ j ⁻¹' N := preimage_mono interior_subset
  let := metrizableSpaceMetric ↥(j ⁻¹' interior N)
  have hd1 : -F.cechD p.1 ∈ F.cechOn (j ⁻¹' interior N) (n + 1 + 1) (m - 1) :=
    cechOn_anti hCN hdp.1
  have hd2 : φ.cech p.1 + G.cechD p.2 ∈ G.cechOn (j ⁻¹' interior N) (n + 1) (m - 1) :=
    cechOn_anti hCN hdp.2
  rw [neg_mem_iff, cechOn, AddSubgroup.mem_comap, PullBack.cech_cechD] at hd1
  rw [cechOn, AddSubgroup.mem_comap, map_add, PullBack.cech_cechD] at hd2
  obtain ⟨w, hw, v, hv, h1, h2⟩ := (h.restrict hC).exists_cech (n := n) (k := k)
    (w := (F.toRestrict _).cech p.1) (v := (G.toRestrict _).cech p.2)
    (fun V => hF _) (fun V => hG _) (cechOn_anti hCN hp.1) (cechOn_anti hCN hp.2)
    (by rwa [show n + 2 = n + 1 + 1 by ring]) hd2
  obtain ⟨w, rfl⟩ := exists_cech_toRestrict w
  obtain ⟨v, rfl⟩ := exists_cech_toRestrict v
  refine ⟨interior N, interior_mem_nhds.2 hN, (w, v), ⟨?_, hv⟩, ?_, ?_⟩
  · rwa [sub_add_cancel]
  · change p.1 - -F.cechD w ∈ F.cechOn _ _ _
    rwa [sub_neg_eq_add, cechOn, AddSubgroup.mem_comap, map_add, PullBack.cech_cechD]
  · change p.2 - (φ.cech w + G.cechD v) ∈ G.cechOn _ _ _
    rw [cechOn, AddSubgroup.mem_comap, map_sub, map_add, PullBack.cech_cechD]
    exact h2

end

section

variable {U : Type u} (F : LocalComplex.{u, v} U) {X : Type u'}

variable {F} in
theorem mem_restrict_univ {C : Set U} {n m : ℤ} {a : F.A} :
    a ∈ (F.restrict C).P univ n m ↔ a ∈ F.P C n m := by
  change a ∈ F.P (Subtype.val '' univ) n m ↔ _
  rw [image_univ, Subtype.range_coe]

theorem toRestrict_cechConst (C : Set U) (a : F.A) :
    (F.toRestrict C).cech (F.cechConst a) = (F.restrict C).cechConst a := by
  funext b x
  cases b <;> rfl

variable [TopologicalSpace U]

variable {F} in
theorem cechConst_mem_cechOn {C : Set U} {n m : ℤ} {a : F.A} (ha : a ∈ F.P C n m) :
    F.cechConst a ∈ F.cechOn C n m := by
  rw [cechOn, AddSubgroup.mem_comap, toRestrict_cechConst]
  exact (F.restrict C).constHom.map_mem (mem_restrict_univ.2 ha)

/-- The elements of a complex with local conditions as constant Čech cochains, in the derived direct
image. -/
abbrev toDirectImage (j : U → X) : (F.pushforward j).Hom (F.directImage j) where
  f := F.cechConst
  f_d a := (F.cechD_cechConst a).symm
  f_mem ha := cechConst_mem_cechOn ha

/-- A complex on `U` is **fine along** the map `j : U → X` if it is fine on the preimages of small
neighbourhoods of the points of `X`, where these are not empty. -/
def IsFineAlong [TopologicalSpace X] (j : U → X) : Prop :=
  ∀ x, ∀ N ∈ 𝓝 x, ∃ N' ∈ 𝓝 x, N' ⊆ N ∧
    ((j ⁻¹' N').Nonempty → (F.restrict (j ⁻¹' N')).IsFine)

variable {F} [TopologicalSpace X] {j : U → X} {m k : ℤ}

/-- A complex that is fine on the open subsets is fine along each continuous map. -/
theorem isFineAlong_of_isOpen (hj : Continuous j)
    (h : ∀ C, IsOpen C → C.Nonempty → (F.restrict C).IsFine) : F.IsFineAlong j := fun _ N hN =>
  ⟨interior N, interior_mem_nhds.2 hN, interior_subset, h _ (isOpen_interior.preimage hj)⟩

/-- **The derived direct image of a fine complex** has the cohomology of the direct image. -/
theorem IsFineAlong.isLocalQuasiIso_toDirectImage (h : F.IsFineAlong j)
    (hF : ∀ V n, n < k → ∀ a ∈ F.P V n m, a ∈ F.P V n (m - 1)) :
    (F.toDirectImage j).IsLocalQuasiIso m := by
  intro x N hN n p hp hdp
  obtain ⟨N', hN', hN'N, hfine⟩ := h x N hN
  replace hp := (F.toDirectImage j).cone.anti hN'N hp
  replace hdp := (F.toDirectImage j).cone.anti hN'N hdp
  rcases (j ⁻¹' N').eq_empty_or_nonempty with h0 | hne
  · refine ⟨N', hN', 0, zero_mem _, ?_⟩
    rw [map_zero, sub_zero]
    change p.1 ∈ F.P (j ⁻¹' N') _ _ ∧ p.2 ∈ F.cechOn (j ⁻¹' N') _ _
    have h1 : p.1 ∈ F.P (j ⁻¹' N') _ _ := hp.1
    rw [h0] at h1 ⊢
    exact ⟨F.mem_empty h1 _, F.mem_cechOn_empty⟩
  · have hd1 : -F.d p.1 ∈ F.P (j ⁻¹' N') (n + 1 + 1) (m - 1) := hdp.1
    have hd2 : F.cechConst p.1 + F.cechD p.2 ∈ F.cechOn (j ⁻¹' N') (n + 1) (m - 1) := hdp.2
    rw [neg_mem_iff] at hd1
    rw [cechOn, AddSubgroup.mem_comap, map_add, PullBack.cech_cechD, toRestrict_cechConst] at hd2
    obtain ⟨a, ha, w, hw, h1, h2⟩ := FilteredComplex.Hom.bijectiveBetween_iff.1
      ((hfine hne).bijectiveBetween_constHom (m := m) (k := k) fun V => hF _) n p.1
        ((F.toRestrict _).cech p.2) ⟨mem_restrict_univ.2 hp.1, mem_restrict_univ.2 hd1⟩ hp.2 hd2
    obtain ⟨w, rfl⟩ := exists_cech_toRestrict w
    refine ⟨N', hN', (a, w), ⟨?_, hw⟩, ?_, ?_⟩
    · rw [sub_add_cancel]
      exact (mem_restrict_univ (F := F)).1 ha
    · change p.1 - -F.d a ∈ F.P _ _ _
      rw [sub_neg_eq_add]
      exact (mem_restrict_univ (F := F)).1 h1
    · change p.2 - (F.cechConst a + F.cechD w) ∈ F.cechOn _ _ _
      rw [cechOn, AddSubgroup.mem_comap, map_sub, map_add, PullBack.cech_cechD,
        toRestrict_cechConst]
      exact h2

end

section

variable {U : Type u} {F : LocalComplex.{u, v} U} {G : LocalComplex.{u, v'} U} {X : Type u'}

/-- The map of the direct images. -/
abbrev Hom.pushforward (φ : F.Hom G) (j : U → X) : (F.pushforward j).Hom (G.pushforward j) where
  f := φ.f
  f_d := φ.f_d
  f_mem := φ.f_mem

end

section

variable {U : Type u} (F : LocalComplex.{u, v} U)

/-- The elements of a complex with local conditions as those of the direct image of its restriction
to a subset. -/
abbrev toPushforward (C : Set U) : F.Hom ((F.restrict C).pushforward (Subtype.val : C → U)) where
  f := AddMonoidHom.id _
  f_d _ := rfl
  f_mem h := F.anti (image_preimage_subset _ _) h

variable {F}

/-- If the conditions over an open set depend only on its points in `C`, the complex is the direct
image of its restriction to `C`. -/
theorem isLocalQuasiIso_toPushforward [TopologicalSpace U] {C : Set U}
    (h : ∀ V, IsOpen V → ∀ n m a, a ∈ F.P (V ∩ C) n m → a ∈ F.P V n m) (m : ℤ) :
    (F.toPushforward C).IsLocalQuasiIso m := by
  intro x N hN n p hp hdp
  have hsub : interior N ∩ C ⊆ Subtype.val '' (Subtype.val ⁻¹' N : Set C) := fun y hy =>
    ⟨⟨y, hy.2⟩, interior_subset (s := N) hy.1, rfl⟩
  refine ⟨interior N, interior_mem_nhds.2 hN, (p.2, 0), ⟨?_, zero_mem _⟩, ?_, ?_⟩
  · rw [sub_add_cancel]
    exact h _ isOpen_interior _ _ _ (F.anti hsub hp.2)
  · change p.1 - -F.d p.2 ∈ F.P _ _ _
    rw [sub_neg_eq_add]
    exact h _ isOpen_interior _ _ _ (F.anti hsub hdp.2)
  · change p.2 - (p.2 + F.d 0) ∈ F.P _ _ _
    simp [zero_mem]

end

end FurtherNotions.DeligneWeight.LocalComplex

end
