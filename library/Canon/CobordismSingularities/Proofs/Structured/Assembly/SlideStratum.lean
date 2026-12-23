import Canon.CobordismSingularities.Proofs.Assembly.Constancy.Slide
import Canon.CobordismSingularities.Bord
import Canon.CobordismSingularities.Structured.Stratum
import Canon.Lemmas.Bordism.Higher.Cup

/-!
# Strata with structure over slid boxes, and strata of objects

The strata with a structure in a bundle, of which the framed strata are a special case, may be
cut down to the boxes of intervals slid as in `Constancy.slideIntervals`, and those of positive
codimension over an index zero in the first direction are empty.  A graph that stays away from
each radial hyperplane by a continuous width stays away from all of them by one.

## Main results

* `CobordismSingularities.Constancy.isBundleStratum_slide`: strata over slid boxes.
* `CobordismSingularities.Constancy.eq_empty_of_isBundleStratum`: singular strata of objects.
* `CobordismSingularities.Constancy.exists_radial_bound_of_widths`: one bound on all radials.
-/

open CategoryTheory Bundle HigherBord

noncomputable section

namespace CobordismSingularities.Constancy

variable {n j c m l : ℕ} {K : Fin n → ℕ} {B : Type} {E : B → Type}
  [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin (n - j))) E)]

/-- The parts of the graphs of a stratum with structure over slid intervals form one. -/
theorem isBundleStratum_slide {I : ∀ d : Fin n, IntSimplex (K d) l}
    {G : Fin m → Set (GraphInf (EuclideanSpace ℝ (Fin (n - j))) E n l)}
    (h : IsBundleStratum c I G) {i : Fin n} (hi : K i = 0)
    (g : ∀ d : Fin n, Fin (K d + 1) →o Fin (K d + 1)) (hg : ∀ d, d < i → g d = OrderHom.id)
    (w : Fin (l + 1) → ℝ) :
    IsBundleStratum c (slideIntervals w I g) fun β =>
      G β ∩ {z | z.1.1.2 ∈ boxFamily (slideIntervals w I g)} := by
  obtain ⟨r, σ, hdisj, hσ⟩ := h
  let J := slideIntervals w I g
  have hcut : ∀ β d t, ∀ x ∈ (σ β).M, (J d).a t x.2.2 ≤ x.2.1 d → x.2.1 d ≤ (J d).b t x.2.2 →
      IsSubmersiveOnAt (n - j + l) (Total.toAmbient '' (σ β).M) (cutProj r n l d)
        (Submodule.prod ⊤ (simplexDirection l)) x.toAmbient := by
    intro β d t x hx h1 h2
    rcases lt_or_ge d i with h | h
    · simp only [J, slideIntervals, hg d h, IntSimplex.conv_self,
        show ∀ I : IntSimplex (K d) l, I.reindex OrderHom.id = I from fun _ => rfl] at h1 h2
      exact (σ β).cut_submersive d t x hx ((hσ β).1 ▸ h1) ((hσ β).1 ▸ h2)
    · obtain ⟨ha, hb⟩ := (σ β).subset_box x hx i
      refine cut_submersive_of_le (σ β) h 0 x hx ha.le ?_
      rw [show (0 : Fin (K i + 1)) = Fin.last (K i) from Fin.ext hi.symm]
      exact hb.le
  have hJ : ∀ β, boxFamily J ⊆ boxFamily (σ β).I := fun β =>
    (hσ β).1 ▸ boxFamily_slideIntervals_subset w I g
  refine ⟨r, fun β => cutDown (σ β) J (hJ β) (hcut β),
    fun β β' hne => (hdisj hne).mono Set.inter_subset_left Set.inter_subset_left, fun β => ?_⟩
  obtain ⟨hI, hsym, F, hF, hlin, hG⟩ := hσ β
  refine ⟨rfl, fun x hx p hp => ⟨hsym x hx.1 p hp, hx.2⟩, ?_⟩
  let φ : cornerBundle (cutDown (σ β) J (hJ β) (hcut β)).M c → cornerBundle (σ β).M c := fun q =>
    ⟨q.1, ⟨q.2.1.1.1,
      (verticalSpace_inter_box (σ β).M _ q.2.1.1.2) ▸ q.2.1.2⟩, q.2.2⟩
  refine ⟨F ∘ φ, hF.comp (Continuous.subtype_mk continuous_subtype_val _),
    fun x hx hpos => ?_, ?_⟩
  · obtain ⟨a, e, he⟩ := hlin x hx.1 hpos
    exact ⟨a, (LinearEquiv.ofEq _ _ (verticalSpace_inter_box (σ β).M _ hx.2)).trans e,
      fun q hq => he (φ q) hq⟩
  · show G β ∩ _ = _
    rw [hG]
    ext z
    constructor
    · rintro ⟨⟨q, rfl⟩, hbox⟩
      have hbox' : q.1.1.2 ∈ boxFamily J := hbox
      exact ⟨⟨q.1, ⟨⟨q.2.1.1, hbox'⟩,
        (verticalSpace_inter_box (σ β).M _ hbox').symm ▸ q.2.1.2⟩, q.2.2⟩, rfl⟩
    · rintro ⟨q, rfl⟩
      exact ⟨⟨φ q, rfl⟩, q.2.1.1.2⟩

/-- With one interval in the first direction a stratum of positive codimension is empty. -/
theorem eq_empty_of_isBundleStratum {I : ∀ d : Fin n, IntSimplex (K d) l}
    {G : Fin m → Set (GraphInf (EuclideanSpace ℝ (Fin (n - j))) E n l)}
    (h : IsBundleStratum c I G) (hn : 0 < n) (hK : K ⟨0, hn⟩ = 0) (hj : 0 < j) (β : Fin m) :
    G β = ∅ := by
  obtain ⟨r, σ, -, hσ⟩ := h
  refine Set.eq_empty_of_forall_notMem fun z hz => ?_
  obtain ⟨x, hx, -⟩ := (hσ β).2.2.exists_mem hz
  exact Set.notMem_empty x
    ((σ β).eq_empty_of_lt_of_eq_zero ⟨0, hn⟩ (show n - j + 0 < n by omega) hK ▸ hx)

omit [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin (n - j))) E)] in
/-- A graph that has, for every codimension, no point within a positive continuous width of the
hyperplane of its radial coordinate has all radial coordinates bounded below by one such
function. -/
theorem exists_radial_bound_of_widths {F : Type} {k : ℕ} {I : ∀ d : Fin n, IntSimplex (K d) l}
    {G : Set (GraphInf F E n l)}
    (h : ∀ i : Fin k, ∃ ε : (Fin n → ℝ) × ExtSimplex l → ℝ, ContinuousOn ε (boxFamily I) ∧
      (∀ q ∈ boxFamily I, 0 < ε q) ∧ ∀ z ∈ G, ε z.1.1.2 ≤ z.1.1.1 (radialCoord k i)) :
    ∃ ε : (Fin n → ℝ) × ExtSimplex l → ℝ, ContinuousOn ε (boxFamily I) ∧
      (∀ q ∈ boxFamily I, 0 < ε q) ∧ ∀ z ∈ G, ∀ a < k, ε z.1.1.2 ≤ z.1.1.1 a := by
  choose ε hc hpos hε using h
  refine ⟨fun q => Finset.univ.inf' Finset.univ_nonempty fun o : Option (Fin k) =>
    o.elim 1 fun i => ε i q, ?_, fun q hq => ?_, fun z hz a ha => ?_⟩
  · refine ContinuousOn.finset_inf'_apply _ fun o _ => ?_
    cases o with
    | none => exact continuousOn_const
    | some i => exact hc i
  · refine (Finset.lt_inf'_iff _).2 fun o _ => ?_
    cases o with
    | none => exact one_pos
    | some i => exact hpos i q hq
  · let i : Fin k := ⟨k - (a + 1), by omega⟩
    refine (Finset.inf'_le (fun o : Option (Fin k) => o.elim 1 fun i => ε i z.1.1.2)
      (Finset.mem_univ (some i))).trans ?_
    have ha' : radialCoord k (i : ℕ) = a := by simp only [radialCoord, i]; omega
    exact ha' ▸ hε i z hz

end CobordismSingularities.Constancy
