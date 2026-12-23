/-
Principal bundles are fibre bundles whose structure group acts on itself by left translations.
-/
import Canon.Topology.PrincipalBundle

/-!
# Principal bundles by charts

The source defines a principal `G`-bundle by a maximal collection of charts `U × G → π⁻¹(U)` whose
transition functions are left translations by continuous functions with values in `G`, and finds
the right action of `G` afterwards.  `IsPrincipalBundle` starts from the action.  The two notions
are the same: the charts that carry the action to right multiplication form such a collection, and
every collection comes from exactly one action.

## Main results

* `Checks.PrincipalBundle.isAtlas_equivariantCharts`,
  `Checks.PrincipalBundle.mem_equivariantCharts`: the equivariant charts of a principal bundle are
  a collection of the source, and a maximal one.
* `Checks.PrincipalBundle.existsUnique_mulAction`: every collection of charts of the source belongs
  to exactly one action, which makes the map a principal bundle.
-/

namespace Checks.PrincipalBundle

variable {G P X : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace P] [TopologicalSpace X]
  {π : P → X}

/-- The charts `e` and `e'` of `π` differ by a transition function: a continuous function `θ` with
values in `G` such that `e` is `e'` followed by the left translations by the elements `θ x`. -/
def HasTransition (e e' : Bundle.Trivialization G π) : Prop :=
  ∃ θ : X → G, ContinuousOn θ (e.baseSet ∩ e'.baseSet) ∧
    ∀ p, π p ∈ e.baseSet ∩ e'.baseSet → (e p).2 = θ (π p) * (e' p).2

/-- A collection of charts of a fibre bundle with fibre `G` and with structure group `G` acting by
left translations: the charts cover the base and have transition functions. -/
def IsAtlas (𝒜 : Set (Bundle.Trivialization G π)) : Prop :=
  (∀ x, ∃ e ∈ 𝒜, x ∈ e.baseSet) ∧ ∀ e ∈ 𝒜, ∀ e' ∈ 𝒜, HasTransition e e'

variable (π) in
/-- The charts that carry the action of `g` to right multiplication by `g⁻¹`. -/
def equivariantCharts [MulAction G P] : Set (Bundle.Trivialization G π) :=
  {e | ∀ p ∈ e.source, ∀ g : G, g • p ∈ e.source ∧ e (g • p) = ((e p).1, (e p).2 * g⁻¹)}

section Action

variable [MulAction G P]

/-- The equivariant charts of a principal bundle cover the base and have transition functions. -/
theorem isAtlas_equivariantCharts (h : IsPrincipalBundle G π) :
    IsAtlas (equivariantCharts (G := G) π) := by
  refine ⟨fun x => ?_, fun e he e' he' => ⟨fun x => e'.coordChange e x 1, ?_, fun p hp => ?_⟩⟩
  · obtain ⟨e, hx, he⟩ := h x
    exact ⟨e, he, hx⟩
  · refine continuous_snd.comp_continuousOn (e.continuousOn_toFun.comp
      (e'.continuousOn_symm_prodMk_left.mono Set.inter_subset_right) fun x hx => ?_)
    exact e.mem_source.2 ((e'.proj_symm_apply' hx.2).symm ▸ hx.1)
  · set q := e'.toOpenPartialHomeomorph.symm (π p, 1) with hq
    have hπq : π q = π p := e'.proj_symm_apply' hp.2
    have hqe' : q ∈ e'.source := e'.mem_source.2 (hπq ▸ hp.2)
    obtain ⟨h1, h2⟩ := he' q hqe' (e' p).2⁻¹
    have hqp : (e' p).2⁻¹ • q = p := by
      refine e'.injOn h1 (e'.mem_source.2 hp.2) (h2.trans ?_)
      rw [hq, e'.apply_symm_apply' hp.2, inv_inv, one_mul]
      exact e'.mk_proj_snd' hp.2
    have h3 := (he q (e.mem_source.2 (hπq ▸ hp.1)) (e' p).2⁻¹).2
    rw [hqp, inv_inv] at h3
    exact congrArg Prod.snd h3

/-- The collection of the equivariant charts of a principal bundle is maximal. -/
theorem mem_equivariantCharts (h : IsPrincipalBundle G π) {e : Bundle.Trivialization G π}
    (he : ∀ e' ∈ equivariantCharts (G := G) π, HasTransition e e') :
    e ∈ equivariantCharts (G := G) π := by
  intro p hp g
  obtain ⟨e', hx, he'⟩ := h (π p)
  obtain ⟨θ, -, hθ⟩ := he e' he'
  have hpe := e.mem_source.1 hp
  obtain ⟨h1, h2⟩ := he' p (e'.mem_source.2 hx) g
  have hπ : π (g • p) = π p := by rw [← e'.coe_fst h1, h2, e'.coe_fst' hx]
  refine ⟨e.mem_source.2 (hπ ▸ hpe), Prod.ext ?_ ?_⟩
  · rw [e.coe_fst' (hπ ▸ hpe), e.coe_fst' hpe, hπ]
  · rw [hθ _ (hπ ▸ ⟨hpe, hx⟩), hθ _ ⟨hpe, hx⟩, hπ, h2, mul_assoc]

end Action

/-- Every collection of charts of a fibre bundle with fibre `G`, with structure group `G` acting by
left translations, belongs to exactly one action of `G` on the total space, and for this action the
map is a principal bundle. -/
theorem existsUnique_mulAction {𝒜 : Set (Bundle.Trivialization G π)} (h : IsAtlas 𝒜) :
    ∃! _a : MulAction G P, 𝒜 ⊆ equivariantCharts π ∧ IsPrincipalBundle G π := by
  choose e he hx using h.1
  let act (g : G) (p : P) : P :=
    (e (π p)).toOpenPartialHomeomorph.symm (π p, (e (π p) p).2 * g⁻¹)
  have key {e' : Bundle.Trivialization G π} (he' : e' ∈ 𝒜) (g : G) {p : P} (hp : p ∈ e'.source) :
      act g p ∈ e'.source ∧ e' (act g p) = ((e' p).1, (e' p).2 * g⁻¹) := by
    have hπ : π (act g p) = π p := (e (π p)).proj_symm_apply' (hx _)
    have hpe := e'.mem_source.1 hp
    obtain ⟨θ, -, hθ⟩ := h.2 e' he' (e (π p)) (he _)
    refine ⟨e'.mem_source.2 (hπ ▸ hpe), Prod.ext ?_ ?_⟩
    · rw [e'.coe_fst' (hπ ▸ hpe), e'.coe_fst' hpe, hπ]
    · rw [hθ _ (hπ.symm ▸ ⟨hpe, hx _⟩), hθ _ ⟨hpe, hx _⟩, hπ, (e (π p)).apply_symm_apply' (hx _),
        mul_assoc]
  have hsrc (p : P) : p ∈ (e (π p)).source := (e (π p)).mem_source.2 (hx _)
  let a : MulAction G P :=
    { smul := act
      one_smul := fun p => (e (π p)).injOn (key (he _) 1 (hsrc p)).1 (hsrc p)
        ((key (he _) 1 (hsrc p)).2.trans (by rw [inv_one, mul_one]; rfl))
      mul_smul := fun g g' p => by
        have h1 := key (he (π p)) g' (hsrc p)
        have h2 := key (he (π p)) g h1.1
        refine (e (π p)).injOn (key (he _) (g * g') (hsrc p)).1 h2.1
          ((key (he _) (g * g') (hsrc p)).2.trans (Eq.trans ?_ h2.2.symm))
        rw [h1.2, mul_inv_rev, mul_assoc] }
  have ha : 𝒜 ⊆ equivariantCharts π := fun e' he' p hp g => key he' g hp
  refine ⟨a, ⟨ha, fun x => ⟨e x, hx x, ha (he x)⟩⟩, fun a' ha' => ?_⟩
  refine MulAction.ext (funext fun g => funext fun p => ?_)
  have h1 := ha'.1 (he (π p)) p (hsrc p) g
  exact (e (π p)).injOn h1.1 (key (he _) g (hsrc p)).1 (h1.2.trans (key (he _) g (hsrc p)).2.symm)

end Checks.PrincipalBundle
