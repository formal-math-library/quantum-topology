/-
The two sides of the neck of a standard component.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Action.Standard
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Separating.Cuts
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Separating.SideFamilies
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.StandardPiece.Neck

/-!
# The sides of the neck

On each side of the neck of a standard component the curves of the handles, counted away from the
neck, are a system, the further curve being the level of the second leg of the handle next to the
neck.  So a group of classes with the twists about these curves, about the neck and, between equal
sides, with one class fixing that of the neck but keeping neither side holds the stabiliser of the
class of the neck.

## Main results

* `BordismPresentation.Separating.componentHandle_inj`: the insides of handles are apart.
* `BordismPresentation.Separating.disjoint_rightLevel_junction`,
  `disjoint_junction_componentNeck`: the curves of the junctions miss the other curves.
* `BordismPresentation.Separating.mem_of_smul_eq_componentNeck`: the stabiliser.
-/

open Set Topology Surface
open scoped Manifold ContDiff
open Manifold (halfLineMk halfLineCoord)

noncomputable section

namespace BordismPresentation.Separating

open BordismB BordismPresentation.Generation BordismPresentation.StandardPiece
open BordismPresentation.Model

variable {J : BuildInput} {g : ℕ} {ι : J.mul.carrier → ℂ} {t : ℝ}

/-- A point of a handle off its incoming end is in that handle only, and once. -/
theorem componentHandle_inj {i j : Fin g} {x x' : (handleBordism J).carrier}
    (hx : ∀ z, x ≠ (handleBordism J).inCollar (halfLineMk 0, z))
    (hx' : ∀ z, x' ≠ (handleBordism J).inCollar (halfLineMk 0, z))
    (e : componentHandle J g i x = componentHandle J g j x') : i = j ∧ x = x' := by
  have key : ∀ (X : BordismB circle circle)
      (F : Fin g → (handleBordism J).carrier → X.carrier),
      X = handleTower (handleBordism J) (handlesValue J 0) g →
      HEq F (towerPiece (handleBordism J) (handlesValue J 0) g) →
      F i x = F j x' → i = j ∧ x = x' := by
    rintro _ _ rfl h
    obtain rfl := eq_of_heq h
    exact (towerPiece_eq_iff _ _ i j hx hx').1
  exact key _ _ (valueBordism_handles J g).1 (valueBordism_handles J g).2
    ((isGluing_glueL_glueR _ _).injective_left ((isGluing_glueL_glueR _ _).injective_right e))

/-- Inner curves of different handles are disjoint. -/
theorem disjoint_componentHandle {i j : Fin g} (hij : i ≠ j)
    {s s' : Set (handleBordism J).carrier} (hs : ∀ w ∈ s, (𝓡∂ 2).IsInteriorPoint w)
    (hs' : ∀ w ∈ s', (𝓡∂ 2).IsInteriorPoint w) :
    Disjoint (componentHandle J g i '' s) (componentHandle J g j '' s') := by
  rw [Set.disjoint_left]
  rintro _ ⟨x, hx, rfl⟩ ⟨x', hx', e⟩
  exact hij (componentHandle_inj ((isInteriorPoint_iff_notMem _ _).1 (hs' x' hx')).1
    ((isInteriorPoint_iff_notMem _ _).1 (hs x hx)).1 e).1.symm

/-- The meridian of a handle of the component. -/
theorem componentMeridian_eq (t : ℝ) (i : Fin g) :
    componentMeridian (I := J) t g i = componentHandle J g i '' handleMeridian J.mul t := by
  simp [componentMeridian]

/-- The longitude of a handle of the component. -/
theorem componentLongitude_eq (ι : J.mul.carrier → ℂ) (i : Fin g) :
    componentLongitude (I := J) ι g i = componentHandle J g i '' handleLongitude J.mul ι := by
  simp [componentLongitude]

/-- The axis in the upper half of a handle is off the incoming end of the handle. -/
theorem glueR_ne_inEnd_of_mem_imagArc (hι : IsStandardPants J.mul ι) {p : J.mul.carrier}
    (hp : p ∈ imagArc ι) (z : circle.carrier) :
    glueR (BordismB.reverse J.mul) J.mul p ≠ (handleBordism J).inCollar (halfLineMk 0, z) := by
  intro e
  obtain ⟨y, -, hy⟩ := ((isGluing_glueL_glueR _ _).eq_iff _ _).1
    (e.trans (glueL_inCollar (BordismB.reverse J.mul) J.mul z).symm).symm
  exact inCollar_notMem_imagArc hι 0 y ((hy : p = J.mul.inCollar (halfLineMk 0, y)) ▸ hp)

/-- A point of the curve of a junction is on the axis in the upper half of the first handle or in
the lower half of the second, off the incoming end of the handle. -/
theorem junction_cases {V : ℕ → Set (valueBordism (fun _ => J.data.obj) (dataHom J.data)
      (closedComponentSentence.{0} g)).carrier}
    (hV : IsJunctionCurves ι g V) {i : ℕ} (hi : i + 1 < g) {w} (hw : w ∈ V i) :
    ∃ p ∈ imagArc ι,
      w = componentHandle J g ⟨i, by omega⟩ (glueR (BordismB.reverse J.mul) J.mul p) ∨
      (w = componentHandle J g ⟨i + 1, hi⟩ (glueL (BordismB.reverse J.mul) J.mul p) ∧
        ∀ z, glueL (BordismB.reverse J.mul) J.mul p ≠
          (handleBordism J).inCollar (halfLineMk 0, z)) := by
  obtain ⟨f, -, hl, hr, e⟩ := hV ⟨i, by omega⟩ ⟨i + 1, hi⟩ rfl
  rw [show V i = _ from e] at hw
  obtain ⟨_, ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩, rfl⟩ := hw
  · exact ⟨p, hp, .inl (hl p)⟩
  · by_cases h : ∃ z, p = J.mul.outCollar (halfLineMk 0, z)
    · obtain ⟨z, rfl⟩ := h
      refine ⟨_, hp, .inl ((congrArg f ?_).trans (hl _))⟩
      exact (((isGluing_glueL_glueR J.mul (BordismB.reverse J.mul)).eq_iff _ _).2
        ⟨z, rfl, rfl⟩).symm
    · refine ⟨p, hp, .inr ⟨hr p, fun z e' => h ⟨z, ?_⟩⟩⟩
      exact (isGluing_glueL_glueR _ _).injective_left
        (e'.trans (glueL_inCollar (BordismB.reverse J.mul) J.mul z).symm)

/-- The levels of the second legs miss the curves of the junctions. -/
theorem disjoint_rightLevel_junction (hι : IsStandardPants J.mul ι)
    {V : ℕ → Set (valueBordism (fun _ => J.data.obj) (dataHom J.data)
      (closedComponentSentence.{0} g)).carrier}
    (hV : IsJunctionCurves ι g V) (k : Fin g) {i : ℕ} (hi : i + 1 < g) :
    Disjoint (componentHandle J g k '' rightLevel J.mul t) (V i) := by
  rw [Set.disjoint_left]
  rintro _ ⟨_, ⟨z, rfl⟩, rfl⟩ hw
  have hin := ((isInteriorPoint_iff_notMem _ _).1
    (isInteriorPoint_glueL_inCollar (W := J.mul) (t := t) (Sum.inr z))).1
  obtain ⟨p, hp, e | ⟨e, hp'⟩⟩ := junction_cases hV hi hw
  · obtain ⟨y, -, hy⟩ := ((isGluing_glueL_glueR _ _).eq_iff _ _).1
      (componentHandle_inj hin (glueR_ne_inEnd_of_mem_imagArc hι hp) e).2
    exact inCollar_notMem_imagArc hι 0 y ((hy : p = J.mul.inCollar (halfLineMk 0, y)) ▸ hp)
  · exact inCollar_notMem_imagArc hι t (Sum.inr z)
      ((isGluing_glueL_glueR (BordismB.reverse J.mul) J.mul).injective_left
        (componentHandle_inj hin hp' e).2 ▸ hp)

/-- The curves of the junctions off the neck miss it. -/
theorem disjoint_junction_componentNeck {a b : ℕ} (hι : IsStandardPants J.mul ι)
    {V : ℕ → Set (valueBordism (fun _ => J.data.obj) (dataHom J.data)
      (closedComponentSentence.{0} (b + (a + 1)))).carrier}
    (hV : IsJunctionCurves ι (b + (a + 1)) V) {i : ℕ} (hi : i + 1 < b + (a + 1)) (hia : i ≠ a) :
    Disjoint (V i) (componentNeck J (a + 1) b) := by
  rw [Set.disjoint_left]
  intro w hw hwn
  obtain ⟨p, hp, rfl | ⟨rfl, -⟩⟩ := junction_cases hV hi hw <;>
    rcases componentHandle_mem_componentNeck hwn with ⟨h, z, e⟩ | ⟨h, z, e⟩
  · exact glueR_ne_inEnd_of_mem_imagArc hι hp z e
  · exact hia (Nat.succ_injective h)
  · exact hia (Nat.succ_injective h)
  · obtain ⟨y, hy, -⟩ := ((isGluing_glueL_glueR _ _).eq_iff _ _).1
      (e.trans (glueR_outCollar (BordismB.reverse J.mul) J.mul z).symm)
    exact inCollar_notMem_imagArc hι 0 y ((congrArg (· ∈ imagArc ι) hy).mp hp)

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [IsManifold (𝓡 2) ∞ X]

/-- **The stabiliser of the class of the neck.**  Let `a + 1` handles be before the neck and
`b + 1` after it.  A group with the twists about the curves of the handles of both sides, about
the second legs and the neck and, if `a = b`, one class fixing that of the neck no representative
of which keeps both sides holds every class fixing that of the neck. -/
theorem mem_of_smul_eq_componentNeck {a b : ℕ} (hι : IsStandardPants J.mul ι) (ht : 0 < t)
    {V : ℕ → Set (valueBordism (fun _ => J.data.obj) (dataHom J.data)
      (closedComponentSentence.{0} (b + 1 + (a + 1)))).carrier}
    (hV : IsJunctionCurves ι (b + 1 + (a + 1)) V)
    (h : IsHandleCurves (b + 1 + (a + 1)) (componentMeridian (I := J) t (b + 1 + (a + 1)))
      (componentLongitude (I := J) ι (b + 1 + (a + 1))) V)
    (Sg : ClosedOriented X (b + 1 + (a + 1)))
    (Φ : (valueBordism (fun _ => J.data.obj) (dataHom J.data)
      (closedComponentSentence.{0} (b + 1 + (a + 1)))).carrier ≃ₜ X)
    (K : Subgroup (HomeoMod Sg.orientation (∅ : Set X)))
    (hM : ∀ i, ∃ τ, IsDehnTwist Sg.orientation ∅
      (Φ '' (componentHandle J _ i '' handleMeridian J.mul t)) τ ∧
        toHomeoMod Sg.orientation τ ∈ K)
    (hR : ∀ i, ∃ τ, IsDehnTwist Sg.orientation ∅
      (Φ '' (componentHandle J _ i '' rightLevel J.mul t)) τ ∧ toHomeoMod Sg.orientation τ ∈ K)
    (hL : ∀ i, ∃ τ, IsDehnTwist Sg.orientation ∅
      (Φ '' (componentHandle J _ i '' handleLongitude J.mul ι)) τ ∧
        toHomeoMod Sg.orientation τ ∈ K)
    (hJ : ∀ i, i + 1 < b + 1 + (a + 1) → i ≠ a → ∃ τ,
      IsDehnTwist Sg.orientation ∅ (Φ '' V i) τ ∧ toHomeoMod Sg.orientation τ ∈ K)
    (hN : ∃ τ, IsDehnTwist Sg.orientation ∅ (Φ '' componentNeck J (a + 1) (b + 1)) τ ∧
      toHomeoMod Sg.orientation τ ∈ K)
    (hγ : IsSimpleClosedCurve (Φ '' componentNeck J (a + 1) (b + 1)))
    (hswap : a = b → ∃ u ∈ K, u • CurveClass.mk _ hγ = CurveClass.mk _ hγ ∧
      ∀ h : diffeoGroup Sg.orientation (∅ : Set X),
        toHomeoMod Sg.orientation (QuotientGroup.mk h) = u →
        (h : X ≃ₜ X) '' (Φ '' componentNeck J (a + 1) (b + 1)) =
          Φ '' componentNeck J (a + 1) (b + 1) →
        ∀ F G, IsCut (valueBordism (fun _ => J.data.obj) (dataHom J.data)
            (closedComponentSentence.{0} (b + 1 + (a + 1)))) (componentNeck J (a + 1) (b + 1)) F G →
          (∀ j : Fin (b + 1 + (a + 1)), a < j → range (componentHandle J _ j) ⊆ F) →
          (∀ j : Fin (b + 1 + (a + 1)), (j : ℕ) ≤ a → range (componentHandle J _ j) ⊆ G) →
          ((h : X ≃ₜ X) '' (Φ '' Fᶜ) ∩ Φ '' Gᶜ).Nonempty)
    {k : HomeoMod Sg.orientation (∅ : Set X)}
    (hk : k • CurveClass.mk _ hγ = CurveClass.mk _ hγ) : k ∈ K := by
  obtain ⟨F, G, hcut, hF, hG⟩ := exists_isCut_componentNeck J a b
  have hmer : ∀ w ∈ handleMeridian J.mul t, (𝓡∂ 2).IsInteriorPoint w :=
    isInteriorPoint_handleMeridian ht
  have hlon : ∀ w ∈ handleLongitude J.mul ι, (𝓡∂ 2).IsInteriorPoint w :=
    isInteriorPoint_handleLongitude hι
  have hlev : ∀ w ∈ rightLevel J.mul t, (𝓡∂ 2).IsInteriorPoint w := isInteriorPoint_rightLevel
  -- curves on the two sides
  have hafter : ∀ {i : Fin (b + 1 + (a + 1))}, a < (i : ℕ) → ∀ {s},
      (∀ w ∈ s, (𝓡∂ 2).IsInteriorPoint w) →
      componentHandle J (b + 1 + (a + 1)) i '' s ⊆ Gᶜ := fun {i} hi {s} hs w hw hwG =>
    Set.disjoint_left.1 (disjoint_componentNeck hs) hw
      (hcut.inter_eq.subset ⟨hF i hi (image_subset_range _ _ hw), hwG⟩)
  have hbefore : ∀ {i : Fin (b + 1 + (a + 1))}, (i : ℕ) ≤ a → ∀ {s},
      (∀ w ∈ s, (𝓡∂ 2).IsInteriorPoint w) →
      componentHandle J (b + 1 + (a + 1)) i '' s ⊆ Fᶜ := fun {i} hi {s} hs w hw hwF =>
    Set.disjoint_left.1 (disjoint_componentNeck hs) hw
      (hcut.inter_eq.subset ⟨hwF, hG i hi (image_subset_range _ _ hw)⟩)
  have hVlon : ∀ {i} (_ : i + 1 < b + 1 + (a + 1)),
      (V i ∩ componentHandle J (b + 1 + (a + 1))
        ⟨i, by omega⟩ '' handleLongitude J.mul ι).Nonempty := by
    intro i hi
    obtain ⟨φ, -, hφ, -⟩ := (h.crossOnce_bv i hi).symm
    rw [componentLongitude_eq ι (⟨i, by omega⟩ : Fin (b + 1 + (a + 1)))] at hφ
    exact ⟨_, hφ.symm ▸ mem_singleton (φ (0, 0))⟩
  have hVafter : ∀ {i}, i + 1 < b + 1 + (a + 1) → a < i → V i ⊆ Gᶜ := fun {i} hi hia =>
    subset_compl_of_cut hcut.isClosed_lower hcut.isClosed_upper
      ((union_comm _ _).trans hcut.union_eq)
      (h.isSimpleClosedCurve_v i hi).isConnected.isPreconnected
      (by rw [inter_comm, hcut.inter_eq]
          exact disjoint_junction_componentNeck hι hV hi (by omega))
      ((hVlon hi).mono (inter_subset_inter_right _
        ((image_subset_range _ _).trans (hF ⟨i, by omega⟩ hia))))
  have hVbefore : ∀ {i}, i + 1 < b + 1 + (a + 1) → i < a → V i ⊆ Fᶜ := fun {i} hi hia =>
    subset_compl_of_cut hcut.isClosed_upper hcut.isClosed_lower hcut.union_eq
      (h.isSimpleClosedCurve_v i hi).isConnected.isPreconnected
      (by rw [hcut.inter_eq]; exact disjoint_junction_componentNeck hι hV hi (by omega))
      ((hVlon hi).mono (inter_subset_inter_right _
        ((image_subset_range _ _).trans (hG ⟨i, by omega⟩ (le_of_lt hia)))))
  have hcross : ∀ i : Fin (b + 1 + (a + 1)), CrossOnce
      (componentHandle J (b + 1 + (a + 1)) i '' rightLevel J.mul t)
      (componentHandle J (b + 1 + (a + 1)) i '' handleLongitude J.mul ι) := fun i =>
    (isInteriorPiece_componentHandle (b + 1 + (a + 1)) i).crossOnce (crossOnce_rightLevel hι ht)
      (fun w hw => hlev w hw.1) ((isInteriorPiece_componentHandle _ i).injective.preimage_image _)
      ((isInteriorPiece_componentHandle (b + 1 + (a + 1)) i).injective.preimage_image _)
      (inter_subset_left.trans (image_subset_range _ _))
  have hRM : ∀ i j : Fin (b + 1 + (a + 1)), Disjoint
      (componentHandle J (b + 1 + (a + 1)) i '' rightLevel J.mul t)
      (componentHandle J (b + 1 + (a + 1)) j '' handleMeridian J.mul t) := fun i j => by
    rcases eq_or_ne i j with rfl | hij
    · exact disjoint_image_of_injective (isInteriorPiece_componentHandle _ i).injective
        disjoint_handleMeridian_rightLevel.symm
    · exact disjoint_componentHandle hij hlev hmer
  -- the handles `a` and `a + 1` next to the neck
  let i₀ : Fin (b + 1 + (a + 1)) := ⟨a, by omega⟩
  let i₁ : Fin (b + 1 + (a + 1)) := ⟨a + 1, by omega⟩
  obtain ⟨F₀, G₀, hcut₀, hF₀, hG₀, hup₀, hdown₀⟩ :=
    exists_isCut_component (isCut_tubes J.mul ht) (b + 1 + (a + 1)) i₀
  obtain ⟨F₁, G₁, hcut₁, hF₁, hG₁, hup₁, hdown₁⟩ :=
    exists_isCut_component (isCut_tubes J.mul ht) (b + 1 + (a + 1)) i₁
  have hγ₁ : componentNeck J (a + 1) (b + 1) = componentHandle J (b + 1 + (a + 1)) i₁ ''
      range fun w : Circle => (handleBordism J).inCollar (halfLineMk 0, w) := componentNeck_eq _ _
  have hB : IsSideSystem Sg K (Φ '' (componentNeck J (a + 1) (b + 1))) (Φ '' Gᶜ) (b + 1) _ _ :=
    isSideSystem_of_cut Sg K Φ
      (handleCurves_segment (k := a + 1) (n := b + 1) h (by omega))
      (γ := componentNeck J (a + 1) (b + 1)) (A := Gᶜ)
      (y := componentHandle J (b + 1 + (a + 1)) i₁ '' rightLevel J.mul t)
      (fun i hi => componentMeridian_eq t (⟨a + 1 + i, by omega⟩ : Fin (b + 1 + (a + 1))) ▸
        hafter (show a < a + 1 + i by omega) hmer)
      (fun i hi => componentLongitude_eq ι (⟨a + 1 + i, by omega⟩ : Fin (b + 1 + (a + 1))) ▸
        hafter (show a < a + 1 + i by omega) hlon)
      (fun i hi => hVafter (by omega) (by omega))
      (hafter (Nat.lt_succ_self a) hlev)
      (componentLongitude_eq ι i₁ ▸ hcross i₁)
      (fun i hi => componentMeridian_eq t (⟨a + 1 + i, by omega⟩ : Fin (b + 1 + (a + 1))) ▸ hRM _ _)
      (fun i hi hi0 => componentLongitude_eq ι (⟨a + 1 + i, by omega⟩ : Fin (b + 1 + (a + 1))) ▸
        disjoint_componentHandle (by simp [i₁, Fin.ext_iff]; omega) hlev hlon)
      (fun i hi => disjoint_rightLevel_junction hι hV _ (by omega))
      hcut₁.isClosed_lower hcut₁.isClosed_upper ((union_comm _ _).trans hcut₁.union_eq)
      (by rw [inter_comm, hcut₁.inter_eq]
          exact (image_union _ _ _).trans (congrArg (· ∪ _) (componentMeridian_eq t i₁).symm))
      (by
        rw [hγ₁]
        refine (image_mono ?_).trans hG₁
        rintro _ ⟨w, rfl⟩
        exact ⟨_, fun ⟨_, _, e⟩ => Set.disjoint_left.1 J.mul.disjoint_range ⟨_, e⟩ ⟨_, rfl⟩,
          glueL_inCollar _ _ _⟩)
      (fun i hi hi0 => by
        have := hup₁ ⟨a + 1 + i, by omega⟩ (by simp [i₁, Fin.lt_def]; omega)
        rw [componentMeridian_eq t (⟨a + 1 + i, by omega⟩ : Fin (b + 1 + (a + 1))),
          componentLongitude_eq ι (⟨a + 1 + i, by omega⟩ : Fin (b + 1 + (a + 1)))]
        exact ⟨(image_subset_range _ _).trans this, (image_subset_range _ _).trans this⟩)
      (fun i hi _ => componentMeridian_eq t (⟨a + 1 + i, by omega⟩ : Fin (b + 1 + (a + 1))) ▸ hM _)
      (fun i hi => componentLongitude_eq ι (⟨a + 1 + i, by omega⟩ : Fin (b + 1 + (a + 1))) ▸ hL _)
      (fun i hi => hJ _ (by omega) (by omega)) (hR i₁)
  have hA : IsSideSystem Sg K (Φ '' (componentNeck J (a + 1) (b + 1))) (Φ '' Fᶜ) (a + 1) _ _ :=
    isSideSystem_of_cut Sg K Φ (handleCurves_reversed (k := a) h (by omega))
      (γ := componentNeck J (a + 1) (b + 1)) (A := Fᶜ)
      (y := componentHandle J (b + 1 + (a + 1)) i₀ '' rightLevel J.mul t)
      (fun i hi => componentMeridian_eq t (⟨a - i, by omega⟩ : Fin (b + 1 + (a + 1))) ▸
        hbefore (show a - i ≤ a by omega) hmer)
      (fun i hi => componentLongitude_eq ι (⟨a - i, by omega⟩ : Fin (b + 1 + (a + 1))) ▸
        hbefore (show a - i ≤ a by omega) hlon)
      (fun i hi => hVbefore (by omega) (by omega))
      (hbefore le_rfl hlev)
      (componentLongitude_eq ι i₀ ▸ hcross i₀)
      (fun i hi => componentMeridian_eq t (⟨a - i, by omega⟩ : Fin (b + 1 + (a + 1))) ▸ hRM _ _)
      (fun i hi hi0 => componentLongitude_eq ι (⟨a - i, by omega⟩ : Fin (b + 1 + (a + 1))) ▸
        disjoint_componentHandle (by simp [i₀, Fin.ext_iff]; omega) hlev hlon)
      (fun i hi => disjoint_rightLevel_junction hι hV _ (by omega))
      hcut₀.isClosed_upper hcut₀.isClosed_lower hcut₀.union_eq
      (by rw [hcut₀.inter_eq]
          exact (image_union _ _ _).trans (congrArg (· ∪ _) (componentMeridian_eq t i₀).symm))
      (by
        rw [hγ₁]
        exact (image_subset_range _ _).trans (hup₀ i₁ (Nat.lt_succ_self a)))
      (fun i hi hi0 => by
        have := hdown₀ ⟨a - i, by omega⟩ (by simp [i₀, Fin.lt_def]; omega)
        rw [componentMeridian_eq t (⟨a - i, by omega⟩ : Fin (b + 1 + (a + 1))),
          componentLongitude_eq ι (⟨a - i, by omega⟩ : Fin (b + 1 + (a + 1)))]
        exact ⟨(image_subset_range _ _).trans this, (image_subset_range _ _).trans this⟩)
      (fun i hi _ => componentMeridian_eq t (⟨a - i, by omega⟩ : Fin (b + 1 + (a + 1))) ▸ hM _)
      (fun i hi => componentLongitude_eq ι (⟨a - i, by omega⟩ : Fin (b + 1 + (a + 1))) ▸ hL _)
      (fun i hi => hJ _ (by omega) (by omega)) (hR i₀)
  refine mem_of_smul_eq (a := a + 1) (b := b + 1) (Nat.succ_pos a) (Nat.succ_pos b) (by omega)
    (Φ.isOpenMap _ hcut.isClosed_upper.isOpen_compl)
    (Φ.isOpenMap _ hcut.isClosed_lower.isOpen_compl)
    (disjoint_image_of_injective Φ.injective (Set.disjoint_left.2 fun w hw hw' =>
      (hcut.union_eq.symm ▸ mem_univ w : w ∈ F ∪ G).elim hw hw'))
    (by rw [← image_union, ← compl_inter, hcut.inter_eq, image_compl_eq (f := Φ) Φ.bijective])
    hN hA hB hγ (fun e => ?_) hk
  obtain ⟨u, hu, hfix, hside⟩ := hswap (Nat.succ_injective e)
  exact ⟨u, hu, hfix, fun h hh hhγ => hside h hh hhγ F G hcut hF hG⟩

end BordismPresentation.Separating
