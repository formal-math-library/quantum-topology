/-
The complement of placed leaves, made into a bordism with the collars of space.
-/
import Canon.Homfly.GraphBasis.Proofs.Closing.Outside
import Canon.Lemmas.Bordism.Cut
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.Front.LeafCollar
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.Front.Model.Member
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionLens.Complement
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionLens.Rounded
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Closings.GluingUnique

/-!
# The complement of placed leaves exists

When the leaves of a gluing are placed as the handlebodies inside lenses, the glued bordism is
cut along the collars of space.  The outer piece is the complement of the handlebodies, and it
differs from the bordism that was glued by a trivial cylinder.

## Main results

* `FieldTheoryResults.Orbifold.exists_placedBicollar`: the collars of space as one bicollar.
* `FieldTheoryResults.Orbifold.exists_isLensComplement`: the complement.
-/

open Set Function Filter Topology BordismB
open scoped Manifold ContDiff
open SkeinStructure.GraphBasis (Model.openSolid Model.toSpace Model.ofSpace)
open Canon.HandlebodyProfile (rounded)
open Canon.DoubleModel (collarLevel)

noncomputable section

universe w

namespace FieldTheoryResults.Orbifold

variable {g : ℕ}

/-- **The height across the band**: minus the collar parameter, held between minus one and one. -/
theorem exists_bandHeight (g : ℕ) : ∃ η : ℝ → ℝ, Continuous η ∧
    (∀ s ∈ Icc (-1 : ℝ) 1, η (collarLevel g s) = -s) ∧ η 0 = 1 ∧
    (∀ l, η l < 0 ↔ collarLevel g 0 < l) ∧ (∀ l, η l ≤ 0 ↔ collarLevel g 0 ≤ l) ∧
    ∀ l, |η l| < 1 → ∃ s ∈ Ioo (-1 : ℝ) 1, collarLevel g s = l := by
  have hm := Canon.DoubleModel.strictMono_collarLevel g
  have hle : collarLevel g (-1) ≤ collarLevel g 1 := hm.monotone (by norm_num)
  let f : Icc (-1 : ℝ) 1 → Icc (collarLevel g (-1)) (collarLevel g 1) := fun s =>
    ⟨collarLevel g s, hm.monotone s.2.1, hm.monotone s.2.2⟩
  have hf : Surjective f := fun l => by
    obtain ⟨s, hs, e⟩ := intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 1)
      (Canon.DoubleModel.contDiff_collarLevel g).continuous.continuousOn l.2
    exact ⟨⟨s, hs⟩, Subtype.ext e⟩
  let e := StrictMono.orderIsoOfSurjective f (fun a b h => hm h) hf
  let s : ℝ → Icc (-1 : ℝ) 1 := fun l => e.symm (projIcc _ _ hle l)
  have hs : ∀ l, collarLevel g (s l) = max (collarLevel g (-1)) (min (collarLevel g 1) l) :=
    fun l => (congrArg Subtype.val (e.apply_symm_apply (projIcc _ _ hle l)) :).trans
      (coe_projIcc _ _ hle l)
  have h₀ : collarLevel g (-1) < collarLevel g 0 := hm (by norm_num)
  have h₁ : collarLevel g 0 < collarLevel g 1 := hm (by norm_num)
  refine ⟨fun l => -(s l : ℝ),
    (continuous_subtype_val.comp (e.symm.continuous.comp continuous_projIcc)).neg,
    fun t ht => ?_, ?_, fun l => ?_, fun l => ?_, fun l hl => ?_⟩
  · show -(s (collarLevel g t) : ℝ) = -t
    simp only [s]
    rw [show projIcc _ _ hle (collarLevel g t) = e ⟨t, ht⟩ from
      projIcc_of_mem hle (f ⟨t, ht⟩).2, e.symm_apply_apply]
  · have := hm.injective ((hs 0).trans (max_eq_left (min_le_right _ _ |>.trans
      (Canon.DoubleModel.collarLevel_mem g _).1.le)))
    simp [this]
  · rw [neg_lt_zero, ← hm.lt_iff_lt, hs, lt_max_iff, lt_min_iff]
    simp [h₁, h₀.not_gt]
  · rw [neg_nonpos, ← hm.le_iff_le, hs, le_max_iff, le_min_iff]
    simp [h₁.le, h₀.not_ge]
  · rw [abs_neg, abs_lt] at hl
    refine ⟨s l, hl, ?_⟩
    have ha := hm hl.1
    have hb := hm hl.2
    rw [hs] at ha hb ⊢
    have := lt_of_not_ge fun h : l ≤ collarLevel g (-1) =>
      ha.not_ge (max_le le_rfl ((min_le_right _ _).trans h))
    have := lt_of_not_ge fun h : collarLevel g 1 ≤ l =>
      hb.not_ge ((le_min le_rfl h).trans (le_max_right _ _))
    rw [min_eq_right (by linarith), max_eq_right (by linarith)]

/-- Inside the rounded handlebody the profile is positive. -/
theorem mem_openRounded_iff (q : ℝ × ℝ × ℝ) :
    q ∈ openRounded g ↔ 0 < rounded g (Skein.ofCoords3 q) := by
  rw [openRounded_eq, mem_ofPred_eq, planeRounded_eq]

/-- The level of a point of the collar. -/
theorem rounded_collarPoint (g : ℕ) (z : Canon.HandlebodyProfile.Surface g) (u : ℝ) :
    rounded g (Skein.ofCoords3 (collarPoint g z u).1) = collarLevel g u := by
  rw [collarPoint, Skein.ofCoords3_coords3, Canon.DoubleModel.rounded_spaceCollar]

/-- The collar is inside the rounded handlebody. -/
theorem collarPoint_mem_openRounded (g : ℕ) (z : Canon.HandlebodyProfile.Surface g) (u : ℝ) :
    (collarPoint g z u).1 ∈ openRounded g := by
  rw [mem_openRounded_iff, rounded_collarPoint]
  exact (Canon.DoubleModel.collarLevel_mem g u).1

variable {B₀ B₁ : BordismB.ClosedOrientedManifold 2} {V : BordismB B₀ B₁}

/-- **The inside of a lens is open** where it is a local diffeomorphism. -/
theorem isOpen_image_inside {Φ : C(closedRounded g, V.carrier)}
    (hloc : ∀ p : ℝ × ℝ × ℝ, p ∈ openRounded g → ∃ F : ℝ × ℝ × ℝ → V.carrier,
      (∀ᶠ q : ℝ × ℝ × ℝ in 𝓝 p, ∀ hq : q ∈ closedRounded g, Φ ⟨q, hq⟩ = F q) ∧
        IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ F p) :
    IsOpen (Φ '' {y : closedRounded g | (y.1 : ℝ × ℝ × ℝ) ∈ openRounded g}) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨⟨p, hp'⟩, hp, rfl⟩
  obtain ⟨F, hF, hFd⟩ := hloc p hp
  rw [hF.self_of_nhds hp']
  have hc : Tendsto hFd.localInverse (𝓝 (F p)) (𝓝 p) := by
    have := hFd.localInverse_contMDiffAt.continuousAt.tendsto
    rwa [hFd.localInverse_left_inv hFd.localInverse_mem_target] at this
  filter_upwards [hFd.localInverse_eventuallyEq_right,
    hc.eventually (hF.and ((isOpen_openRounded _).mem_nhds hp))] with x hx ⟨hq, hqo⟩
  have hqc : hFd.localInverse x ∈ closedRounded g :=
    (mem_closedRounded_iff _).2 ((mem_openRounded_iff _).1 hqo).le
  exact ⟨⟨_, hqc⟩, hqo, (hq hqc).trans hx⟩

/-- **A height on the lenses**: a function that is given on every lens by the level and is one
outside. -/
theorem exists_lensHeight {ι : Type} [Finite ι] {k : ι → ℕ}
    {Φ : ∀ i, C(closedRounded (k i), V.carrier)} (hinj : ∀ i, Injective (Φ i))
    (hopen : ∀ i, IsOpen (Φ i '' {y : closedRounded (k i) | (y.1 : ℝ × ℝ × ℝ) ∈ openRounded (k i)}))
    (hdisj : ∀ (i i' : ι) (y : closedRounded (k i)) (y' : closedRounded (k i')),
      (y.1 : ℝ × ℝ × ℝ) ∈ openRounded (k i) → Φ i y = Φ i' y' → i = i')
    {η : ι → ℝ → ℝ} (hη : ∀ i, Continuous (η i)) (hη0 : ∀ i, η i 0 = 1) :
    ∃ h : V.carrier → ℝ, Continuous h ∧
      (∀ i (y : closedRounded (k i)), h (Φ i y) = η i (rounded (k i) (Skein.ofCoords3 y.1))) ∧
      ∀ x, h x < 1 → ∃ (i : ι) (y : closedRounded (k i)),
        Φ i y = x ∧ (y.1 : ℝ × ℝ × ℝ) ∈ openRounded (k i) := by
  classical
  have hlev : ∀ (i : ι) (y : closedRounded (k i)),
      0 ≤ rounded (k i) (Skein.ofCoords3 y.1) := fun i y => (mem_closedRounded_iff _).1 y.2
  have hzero : ∀ (i : ι) (y : closedRounded (k i)), (y.1 : ℝ × ℝ × ℝ) ∉ openRounded (k i) →
      rounded (k i) (Skein.ofCoords3 y.1) = 0 := fun i y hy =>
    le_antisymm (not_lt.1 ((mem_openRounded_iff _).not.1 hy)) (hlev i y)
  set h : V.carrier → ℝ := fun x =>
    if e : ∃ (i : ι) (y : closedRounded (k i)), Φ i y = x then
      η e.choose (rounded (k e.choose) (Skein.ofCoords3 e.choose_spec.choose.1))
    else 1
  have hh : ∀ i (y : closedRounded (k i)),
      h (Φ i y) = η i (rounded (k i) (Skein.ofCoords3 y.1)) := fun i y => by
    have e : ∃ (i' : ι) (y' : closedRounded (k i')), Φ i' y' = Φ i y := ⟨i, y, rfl⟩
    simp only [h, dif_pos e]
    have key : ∀ (i' : ι) (y' : closedRounded (k i')), Φ i' y' = Φ i y →
        η i' (rounded (k i') (Skein.ofCoords3 y'.1)) =
          η i (rounded (k i) (Skein.ofCoords3 y.1)) := fun i' y' he => by
      by_cases hy : y.1 ∈ openRounded (k i)
      · obtain rfl := hdisj i i' y y' hy he.symm
        rw [hinj i he]
      by_cases hy' : y'.1 ∈ openRounded (k i')
      · obtain rfl := hdisj i' i y' y hy' he
        rw [hinj i' he]
      rw [hzero i y hy, hzero i' y' hy', hη0, hη0]
    exact key _ _ e.choose_spec.choose_spec
  refine ⟨h, ?_, hh, fun x hx => ?_⟩
  · let C : Option ι → Set V.carrier := fun o => o.elim
      (⋃ i, Φ i '' {y : closedRounded (k i) | (y.1 : ℝ × ℝ × ℝ) ∈ openRounded (k i)})ᶜ
      fun i => range (Φ i)
    have hcompact : ∀ i, CompactSpace (closedRounded (k i)) := fun i =>
      isCompact_iff_compactSpace.1 (isCompact_closedRounded (g := k i))
    refine (locallyFinite_of_finite C).continuous (eq_univ_of_forall fun x => ?_)
      (fun o => ?_) fun o => ?_
    · by_cases hx : x ∈
          ⋃ i, Φ i '' {y : closedRounded (k i) | (y.1 : ℝ × ℝ × ℝ) ∈ openRounded (k i)}
      · obtain ⟨i, y, -, e⟩ := mem_iUnion.1 hx
        exact mem_iUnion.2 ⟨some i, y, e⟩
      · exact mem_iUnion.2 ⟨none, hx⟩
    · cases o with
      | none => exact (isOpen_iUnion hopen).isClosed_compl
      | some i => exact (isCompact_range (Φ i).continuous).isClosed
    · cases o with
      | none =>
        refine (continuousOn_const (c := (1 : ℝ))).congr fun x hx => ?_
        by_cases e : ∃ (i : ι) (y : closedRounded (k i)), Φ i y = x
        · obtain ⟨i, y, rfl⟩ := e
          rw [hh, hzero i y fun hy => hx (mem_iUnion.2 ⟨i, y, hy, rfl⟩), hη0]
        · simp only [h, dif_neg e]
      | some i =>
        show ContinuousOn h (range (Φ i))
        rw [← image_univ, ((Φ i).continuous.isClosedEmbedding
          (hinj i)).isInducing.continuousOn_image_iff, continuousOn_univ]
        exact ((hη i).comp ((Canon.HandlebodyProfile.contDiff_rounded _).continuous.comp
          (Skein.ofCoords3.continuous.comp continuous_subtype_val))).congr fun y => (hh i y).symm
  · by_cases e : ∃ (i : ι) (y : closedRounded (k i)), Φ i y = x
    · obtain ⟨i, y, rfl⟩ := e
      refine ⟨i, y, rfl, (mem_openRounded_iff _).2 ((hlev i y).lt_of_ne fun h0 => hx.ne ?_)⟩
      rw [hh, ← h0, hη0]
    · simp only [h, dif_neg e, lt_self_iff_false] at hx

variable {I : Type w} {G : I → ℕ} {l : FreeMagma (Option I)}

/-- **The collars of space as one bicollar** of the surfaces of a list. -/
theorem exists_placedBicollar {Φ : ∀ i : ListLeaf l, C(closedRounded (G i.label), V.carrier)}
    (hinj : ∀ i, Injective (Φ i))
    (hloc : ∀ (i : ListLeaf l) (p : ℝ × ℝ × ℝ), p ∈ openRounded (G i.label) →
      ∃ F : ℝ × ℝ × ℝ → V.carrier,
        (∀ᶠ q : ℝ × ℝ × ℝ in 𝓝 p, ∀ hq : q ∈ closedRounded (G i.label), Φ i ⟨q, hq⟩ = F q) ∧
          IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ F p)
    (hdisj : ∀ (i k : ListLeaf l) (y : closedRounded (G i.label)) (y' : closedRounded (G k.label)),
      (y.1 : ℝ × ℝ × ℝ) ∈ openRounded (G i.label) → Φ i y = Φ k y' → i = k) :
    ∃ β : ℝ × (listSurface (fun a => atomSurface (G a)) l).surface.carrier → V.carrier,
      (∀ (i : ListLeaf l) (t : ℝ) (z : (atomSurface (G i.label)).surface.carrier),
        β (t, ListLeaf.surfaceMap (fun a => atomSurface (G a)) l i z) =
          Φ i (collarPoint (G i.label) z (-t))) ∧
      Injective β ∧ IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ β := by
  choose idx foot hfoot using
    fun y => ListLeaf.exists_surfaceMap_eq (A := fun a => atomSurface (G a)) l y
  let β : ℝ × (listSurface (fun a => atomSurface (G a)) l).surface.carrier → V.carrier := fun p =>
    Φ (idx p.2) (collarPoint (G (idx p.2).label) (foot p.2) (-p.1))
  have hβ : ∀ (i : ListLeaf l) (t : ℝ) (z : (atomSurface (G i.label)).surface.carrier),
      β (t, ListLeaf.surfaceMap (fun a => atomSurface (G a)) l i z) =
        Φ i (collarPoint (G i.label) z (-t)) := by
    intro i t z
    have key : ∀ (k : ListLeaf l) (z' : (atomSurface (G k.label)).surface.carrier),
        ListLeaf.surfaceMap (fun a => atomSurface (G a)) l k z' =
          ListLeaf.surfaceMap (fun a => atomSurface (G a)) l i z →
        Φ k (collarPoint (G k.label) z' (-t)) = Φ i (collarPoint (G i.label) z (-t)) :=
      fun k z' e => by
        obtain rfl := ListLeaf.eq_of_surfaceMap_eq e
        rw [ListLeaf.injective_surfaceMap l k e]
    exact key _ _ (hfoot _)
  have hsurj : ∀ p : ℝ × (listSurface (fun a => atomSurface (G a)) l).surface.carrier,
      ∃ (i : ListLeaf l) (t : ℝ) (z : (atomSurface (G i.label)).surface.carrier),
        p = (t, ListLeaf.surfaceMap (fun a => atomSurface (G a)) l i z) :=
    fun p => ⟨_, p.1, _, Prod.ext rfl (hfoot p.2).symm⟩
  refine ⟨β, hβ, fun p p' e => ?_, fun p => ?_⟩
  · obtain ⟨i, t, z, rfl⟩ := hsurj p
    obtain ⟨k, t', z', rfl⟩ := hsurj p'
    rw [hβ, hβ] at e
    obtain rfl := hdisj i k _ _ (collarPoint_mem_openRounded _ _ _) e
    have := Canon.DoubleModel.injective_spaceCollar _
      (Knot.coords3_injective (congrArg Subtype.val (hinj i e)))
    have h₁ : z = z' := congrArg Prod.fst this
    have h₂ : -t = -t' := congrArg Prod.snd this
    rw [h₁, neg_inj.1 h₂]
  · obtain ⟨i, t, z, rfl⟩ := hsurj p
    obtain ⟨F, hF, hFd⟩ := hloc i _ (collarPoint_mem_openRounded (G i.label) z (-t))
    refine Manifold.isLocalDiffeomorphAt_of_comp_right
      (j := Prod.map id (ListLeaf.surfaceMap (fun a => atomSurface (G a)) l i)) (w := (t, z))
      (IsLocalDiffeomorphAt.prodMap ((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph t)
        (ListLeaf.isLocalDiffeomorph_surfaceMap (A := fun a => atomSurface (G a)) l i z)) ?_
    refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
      ((SkeinStructure.GraphBasis.Model.isLocalDiffeomorph_bicollar (G i.label) (t, z)).comp
        _ _ hFd) ?_
    filter_upwards [(SkeinStructure.GraphBasis.Model.isLocalDiffeomorph_bicollar (G i.label)
      (t, z)).contMDiffAt.continuousAt.eventually hF] with q hq
    show F _ = β (q.1, ListLeaf.surfaceMap (fun a => atomSurface (G a)) l i q.2)
    rw [hβ, ← hq (collarPoint (G i.label) q.2 (-q.1)).2]
    rfl

variable
  {W : ExtendedBordismB (listSurface (fun a => atomSurface (G a)) l) ExtendedSurface.empty}
  {X : ExtendedBordismB ExtendedSurface.empty ExtendedSurface.empty}
  {j₁ : (listFilling (fun a => memberFilling (G a)) l).toBordismB.carrier → X.toBordismB.carrier}
  {j₂ : W.toBordismB.carrier → X.toBordismB.carrier}

/-- **The complement of placed leaves.**  Leaves placed as the handlebodies inside lenses, which
inside are local diffeomorphisms and do not meet other lenses, leave a bordism that runs along
the collars of space and differs from the glued one by a trivial cylinder. -/
theorem exists_isLensComplement
    (hX : (listFilling (fun a => memberFilling (G a)) l).IsGluing W X j₁ j₂)
    (Ψ : X.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ V.carrier)
    (hΨ : X.toBordismB.orientation.Preserves V.orientation Ψ)
    {Φ : ∀ i : ListLeaf l, C(closedRounded (G i.label), V.carrier)}
    (hinj : ∀ i, Injective (Φ i))
    (hloc : ∀ (i : ListLeaf l) (p : ℝ × ℝ × ℝ), p ∈ openRounded (G i.label) →
      ∃ F : ℝ × ℝ × ℝ → V.carrier,
        (∀ᶠ q : ℝ × ℝ × ℝ in 𝓝 p, ∀ hq : q ∈ closedRounded (G i.label), Φ i ⟨q, hq⟩ = F q) ∧
          IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ F p)
    (hdisj : ∀ (i k : ListLeaf l) (y : closedRounded (G i.label)) (y' : closedRounded (G k.label)),
      (y.1 : ℝ × ℝ × ℝ) ∈ openRounded (G i.label) → Φ i y = Φ k y' → i = k)
    (hplace : ∀ (i : ListLeaf l) (w : (SkeinStructure.GraphBasis.Model.bordism (G i.label)).carrier)
      (h : Model.toSpace (G i.label) w ∈ closedRounded (G i.label)),
      Ψ (j₁ (ListLeaf.map (fun a => memberFilling (G a)) l i w)) = Φ i ⟨_, h⟩) :
    ∃ W' : ExtendedBordismB (listSurface (fun a => atomSurface (G a)) l) ExtendedSurface.empty,
      (∃ h₁ h₂, (trivialCylinder _).IsGluing W W' h₁ h₂) ∧
      ∃ j : C(W'.toBordismB.carrier, V.carrier), IsLensComplement Φ W'.toBordismB
          (ListLeaf.surfaceMap (fun a => atomSurface (G a)) l) j ∧
        (listFilling (fun a => memberFilling (G a)) l).IsGluing W' X j₁ (Ψ.symm ∘ j) := by
  set σ := ListLeaf.surfaceMap (fun a => atomSurface (G a)) l
  choose η hη hηs hη0 hηlt hηle hηabs using fun i : ListLeaf l => exists_bandHeight (G i.label)
  obtain ⟨h, hcont, hh, hout⟩ := exists_lensHeight (k := fun i : ListLeaf l => G i.label) hinj
    (fun i => isOpen_image_inside (hloc i)) hdisj hη hη0
  obtain ⟨β₀, hβ₀, hβinj, hβd₀⟩ := exists_placedBicollar hinj hloc hdisj
  set β : ℝ × (listSurface (fun a => atomSurface (G a)) l).surface.carrier →
      X.toBordismB.carrier := fun p => Ψ.symm (β₀ p)
  have hβd : ∀ p, IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ β p := fun p =>
    (hβd₀ p).comp _ _ (Ψ.symm.isLocalDiffeomorph _)
  have hsurj : ∀ p : ℝ × (listSurface (fun a => atomSurface (G a)) l).surface.carrier,
      ∃ (i : ListLeaf l) (t : ℝ) (z : (atomSurface (G i.label)).surface.carrier),
        p = (t, σ i z) := fun p => by
    obtain ⟨i, z, e⟩ := ListLeaf.exists_surfaceMap_eq (A := fun a => atomSurface (G a)) l p.2
    exact ⟨i, p.1, z, Prod.ext rfl e.symm⟩
  have hhβ : ∀ p, |p.1| < (1 : ℝ) → h (Ψ (β p)) = p.1 := fun p hp => by
    obtain ⟨i, t, z, rfl⟩ := hsurj p
    show h (Ψ (Ψ.symm (β₀ (t, σ i z)))) = t
    rw [Ψ.apply_symm_apply, hβ₀, hh,
      show rounded _ (Skein.ofCoords3 (collarPoint (G i.label) z (-t)).1) = _ from
        rounded_collarPoint _ _ _,
      hηs i _ (by rw [mem_Icc]; constructor <;> linarith [abs_lt.1 hp]), neg_neg]
  have hb : ∀ p, p.1 ≤ (0 : ℝ) → β p =
      bicollar (listFilling (fun a => memberFilling (G a)) l).toBordismB W.toBordismB j₁ j₂ p :=
    fun p hp => by
      obtain ⟨i, t, z, rfl⟩ := hsurj p
      show Ψ.symm (β₀ (t, σ i z)) = _
      rw [hβ₀, bicollar_of_nonpos hp,
        ← ListLeaf.map_outCollar (fun a => memberFilling (G a)) l i (_, z)]
      refine Ψ.injective ((Ψ.apply_symm_apply _).trans ?_)
      have e := SkeinStructure.GraphBasis.Model.toSpace_outCollar_halfLineMk (G i.label)
        (neg_nonneg.2 hp) z
      rw [neg_neg] at e
      refine ((hplace i _ ?_).trans (congrArg (Φ i) (Subtype.ext e))).symm
      exact mem_of_eq_of_mem e (collarPoint (G i.label) z (-t)).2
  have hβo : ∀ p, (Manifold.lineOrientation.prod
      (listSurface (fun a => atomSurface (G a)) l).surface.orientation).PreservesAt
        X.toBordismB.orientation β p := by
    rintro ⟨t, y⟩
    let S := {s : ℝ | (Manifold.lineOrientation.prod
      (listSurface (fun a => atomSurface (G a)) l).surface.orientation).PreservesAt
        X.toBordismB.orientation β (s, y)}
    have hc : Continuous fun s : ℝ => (s, y) := continuous_id.prodMk continuous_const
    have hSo : IsOpen S := isOpen_iff_mem_nhds.2 fun s hs =>
      hc.continuousAt.eventually (hs.eventually ((hβd (s, y)).contMDiffAt.of_le (by simp)))
    have hSc : IsClosed S := isClosed_iff_clusterPt.2 fun (s : ℝ) hs =>
      Manifold.Orientation.preservesAt_of_mem_closure_of_isLocalDiffeomorphAt (by simp)
        (hβd (s, y)) (map_mem_closure (f := fun r : ℝ => (r, y)) hc
          (mem_closure_iff_clusterPt.2 hs) fun _ h => h)
    have h1 : (-1 : ℝ) ∈ S := by
      refine (preserves_bicollar hX.1 ((-1 : ℝ), y)).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_Iio.preimage continuous_fst).mem_nhds
        (show ((-1 : ℝ), y).1 < 0 by norm_num)] with q hq
      exact (hb q (le_of_lt hq)).symm
    exact (IsClopen.eq_univ ⟨hSc, hSo⟩ ⟨-1, h1⟩ ▸ mem_univ t : t ∈ S)
  have hrange : range j₁ = {x | h (Ψ x) ≤ 0} := by
    ext x
    constructor
    · rintro ⟨w', rfl⟩
      obtain ⟨i, ⟨w, rfl⟩, -⟩ :=
        ListLeaf.existsUnique_mem_range (fun a => memberFilling (G a)) l w'
      have hs : Model.toSpace (G i.label) w ∈ SkeinStructure.GraphBasis.Model.solid (G i.label) :=
        SkeinStructure.GraphBasis.Model.range_toSpace (G i.label) ▸ mem_range_self w
      have hc : Model.toSpace (G i.label) w ∈ closedRounded (G i.label) :=
        (mem_closedRounded_iff _).2 ((half_pos
          (Canon.StandardCollar.level_spec _).1).le.trans hs)
      show h _ ≤ 0
      rw [hplace i w hc, hh, hηle, Canon.DoubleModel.collarLevel_zero]
      exact hs
    · intro hx
      obtain ⟨i, y, he, -⟩ := hout (Ψ x) (lt_of_le_of_lt hx zero_lt_one)
      have hx' : h (Ψ x) ≤ 0 := hx
      rw [← he, hh, hηle, Canon.DoubleModel.collarLevel_zero] at hx'
      refine ⟨ListLeaf.map (fun a => memberFilling (G a)) l i (Model.ofSpace (G i.label) y.1),
        Ψ.injective ?_⟩
      have e := SkeinStructure.GraphBasis.Model.toSpace_ofSpace (G i.label) (p := y.1) hx'
      refine ((hplace i _ ?_).trans ((congrArg (Φ i) (Subtype.ext e)).trans he))
      exact mem_of_eq_of_mem e y.2
  -- the cut
  obtain ⟨W', k, hks, -, hkr, hkd, ⟨ε, hε, hkc⟩, -, hglue⟩ := exists_isGluing_of_bicollar
    X.toBordismB β (h ∘ Ψ) one_pos (hcont.comp Ψ.continuous) (fun p _ => hβd p)
    (Ψ.symm.injective.comp hβinj).injOn
    (fun p _ => (hβo (_, p.2)).halfCollar ((hβd _).mdifferentiableAt (by simp))) hhβ
    (fun x hx => by
      have hx₀ : |h (Ψ x)| < 1 := hx
      obtain ⟨i, y, he, -⟩ := hout (Ψ x) (abs_lt.1 hx₀).2
      rw [← he, hh] at hx₀
      obtain ⟨s, hs, e⟩ := hηabs i _ hx₀
      obtain ⟨⟨z, s'⟩, hz⟩ := Canon.DoubleModel.exists_spaceCollar_eq (G i.label)
        (q := Skein.ofCoords3 y.1) (by rw [← e]; exact (Canon.DoubleModel.collarLevel_mem _ _).1)
        (by rw [← e]; exact (Canon.DoubleModel.collarLevel_mem _ _).2)
      have hs' : s' = s := (Canon.DoubleModel.strictMono_collarLevel _).injective
        (by rw [e, ← hz, Canon.DoubleModel.rounded_spaceCollar])
      refine ⟨(-s, σ i z), show |-s| < 1 by rwa [abs_neg, abs_lt], ?_⟩
      refine Ψ.injective ((Ψ.apply_symm_apply _).trans ?_)
      refine (hβ₀ i (-s) z).trans ((congrArg (Φ i) (Subtype.ext ?_)).trans he)
      rw [neg_neg]
      show Knot.coords3 (Canon.DoubleModel.spaceCollar _ (z, s)) = y.1
      rw [← hs', hz, Skein.coords3_ofCoords3])
    ⟨1, one_pos, fun p => isEmptyElim (α := ExtendedSurface.empty.surface.carrier) p.2⟩
    ⟨1, one_pos, fun p => isEmptyElim (α := ExtendedSurface.empty.surface.carrier) p.2⟩
  have hgl := hglue (listFilling (fun a => memberFilling (G a)) l).toBordismB j₁
    hX.1.continuous_left hX.1.injective_left hrange
    (fun w hw => ⟨hX.1.isLocalDiffeomorphAt_left w hw, hX.1.preservesAt_left w hw⟩)
    ⟨1, one_pos, fun ⟨u, y⟩ _ => by
      show j₁ _ = β (-Manifold.halfLineCoord u, y)
      rw [hb _ (neg_nonpos.2 (Manifold.halfLineCoord_nonneg u)), bicollar_of_nonpos
        (neg_nonpos.2 (Manifold.halfLineCoord_nonneg u)), neg_neg]
      exact congrArg
        (fun v => j₁ ((listFilling (fun a => memberFilling (G a)) l).toBordismB.outCollar (v, y)))
        (Manifold.halfLineMk_coord u).symm⟩
    ⟨1, one_pos, fun p => isEmptyElim (α := ExtendedSurface.empty.surface.carrier) p.2⟩
  -- the weights
  have heq := hX.1.equiv_right_of_comp_left_eq hgl (Diffeomorph.refl _ _ _)
    (Manifold.Orientation.Preserves.id _) (fun _ => rfl) (fun _ => rfl)
  obtain ⟨βf, hβf, hw⟩ := hX.2
  obtain ⟨e, he⟩ := heq
  have hX' : (listFilling (fun a => memberFilling (G a)) l).IsGluing
      (⟨W', W.weight⟩ : ExtendedBordismB (listSurface (fun a => atomSurface (G a)) l)
        ExtendedSurface.empty) X j₁ k :=
    ⟨hgl, βf, hβf, by rw [hw, CGP.IsBordismEquiv.pullLagrangian_eq (e := e) he]⟩
  refine ⟨⟨W', W.weight⟩, exists_isGluing_trivialCylinder hX hX' (Diffeomorph.refl _ _ _)
    (Manifold.Orientation.Preserves.id _) (fun _ => rfl) (fun _ => rfl) rfl,
    ⟨Ψ ∘ k, Ψ.continuous.comp hks.continuous⟩,
    ⟨inferInstanceAs (IsEmpty ExtendedSurface.empty.surface.carrier),
      Ψ.injective.comp hgl.injective_right, ?_, fun w hw' => ?_,
      fun y => ListLeaf.exists_surfaceMap_eq l y, ListLeaf.isLocalDiffeomorph_surfaceMap l,
      fun i => ?_⟩, ?_⟩
  · show range (Ψ ∘ k) = _
    ext v
    rw [range_comp, hkr, mem_compl_iff, mem_iUnion]
    constructor
    · rintro ⟨x, hx, rfl⟩ ⟨i, y, hy, e⟩
      refine (not_lt.2 (show 0 ≤ h (Ψ x) from hx)) ?_
      rw [← e, hh, hηlt, Canon.DoubleModel.collarLevel_zero]
      exact hy
    · intro hv
      refine ⟨Ψ.symm v, show (0 : ℝ) ≤ h (Ψ (Ψ.symm v)) from ?_, Ψ.apply_symm_apply v⟩
      rw [Ψ.apply_symm_apply]
      refine not_lt.1 fun hlt => hv ?_
      obtain ⟨i, y, rfl, -⟩ := hout _ (hlt.trans zero_lt_one)
      rw [hh, hηlt, Canon.DoubleModel.collarLevel_zero] at hlt
      exact ⟨i, y, hlt, rfl⟩
  · have hw'' : w ∉ W'.inCollar '' {p | p.1.1 0 = 0} := fun hc => hw' (by
      rw [W'.boundary_eq]
      exact Or.inl hc)
    obtain ⟨hd, ho⟩ := hkd w hw''
    exact ⟨IsLocalDiffeomorphAt.comp _ _ hd (Ψ.isLocalDiffeomorph _),
      (hΨ _).comp ho (Ψ.contMDiff.mdifferentiable (by simp) _) (hd.mdifferentiableAt (by simp))⟩
  · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hε)] with u hu huε z
    have hu' : Manifold.halfLineCoord (Manifold.halfLineMk u) = u :=
      Manifold.halfLineCoord_mk_of_nonneg hu
    show Ψ (k _) = _
    rw [hkc _ (lt_of_eq_of_lt hu' huε), show ((Manifold.halfLineMk u).1 0 : ℝ) = u from hu']
    show Ψ (Ψ.symm (β₀ (u, σ i z))) = _
    rw [Ψ.apply_symm_apply, hβ₀]
  · show (listFilling (fun a => memberFilling (G a)) l).IsGluing
      (⟨W', W.weight⟩ : ExtendedBordismB (listSurface (fun a => atomSurface (G a)) l)
        ExtendedSurface.empty) X j₁ (Ψ.symm ∘ Ψ ∘ k)
    rw [← comp_assoc, show (Ψ.symm ∘ Ψ : X.toBordismB.carrier → _) = id from
      funext Ψ.symm_apply_apply, id_comp]
    exact hX'

end FieldTheoryResults.Orbifold

end
