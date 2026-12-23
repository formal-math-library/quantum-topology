import Canon.CobordismSingularities.Structured.Stratum
import Canon.Bordism.Higher.Structured
import Canon.Lemmas.Bordism.Higher.FibrePreimage
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Strata with no point on their hyperplanes

A stratum, with a structure in any bundle, with no point on the hyperplanes of its radial
coordinates is the same as a tuple of structured bordisms with positive radial coordinates: such a
tuple is the positive part of the disjoint union of its reflections.

## Main results

* `CobordismSingularities.Constancy.isBundleStratum_of_pos`: a positive tuple is a stratum.
* `CobordismSingularities.Constancy.exists_tuple_of_isBundleStratum`: a stratum off the hyperplanes
  is a tuple. -/

open Bundle HigherBord
open scoped ContDiff

noncomputable section

namespace CobordismSingularities.Constancy

variable {r n j c l m : ℕ} {B : Type} [TopologicalSpace B] {E : B → Type} {K : Fin n → ℕ}
  [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin (n - j))) E)]
  [∀ b, TopologicalSpace (E b)] [FiberBundle (EuclideanSpace ℝ (Fin (n - j))) E]
  [VectorBundle ℝ (EuclideanSpace ℝ (Fin (n - j))) E]

/-- The change of sign of the coordinates in `s`. -/
def flip (s : Finset (Fin r)) : (Fin r → ℝ) →L[ℝ] Fin r → ℝ :=
  ContinuousLinearMap.pi fun p => (if p ∈ s then -1 else (1 : ℝ)) • ContinuousLinearMap.proj p

/-- The coordinates of a change of sign. -/
theorem flip_apply (s : Finset (Fin r)) (v : Fin r → ℝ) (p : Fin r) :
    flip s v p = if p ∈ s then -(v p) else v p := by
  by_cases h : p ∈ s <;> simp [flip, h]

/-- A change of sign is an involution. -/
theorem flip_flip (s : Finset (Fin r)) (v : Fin r → ℝ) : flip s (flip s v) = v :=
  funext fun p => by rw [flip_apply, flip_apply]; split_ifs <;> simp

/-- No change of sign is the identity. -/
theorem flip_empty (v : Fin r → ℝ) : flip (∅ : Finset (Fin r)) v = v :=
  funext fun p => by simp [flip_apply]

/-- The vertical map of a change of sign is onto. -/
theorem exists_fderiv_flip (s : Finset (Fin r)) (x : Ambient r n l) (u : Fin r → ℝ) :
    ∃ v, fderiv ℝ (fun e : Ambient r n l => flip s e.1) x (v, 0) = u := by
  refine ⟨flip s u, ?_⟩
  rw [show (fun e : Ambient r n l => flip s e.1) =
    (flip s).comp (ContinuousLinearMap.fst ℝ _ _) from rfl, ContinuousLinearMap.fderiv]
  exact flip_flip s u

/-- A family with changed signs. -/
def flipFamily (σ : PBordSimplex r (n - j) n K l) (s : Finset (Fin r)) :
    PBordSimplex r (n - j) n K l :=
  σ.fibrePreimage (fun e => flip s e.1) ((flip s).contDiff.comp contDiff_fst)
    (exists_fderiv_flip s) (((flip s).lipschitz.isBounded_image σ.isBounded).subset (by
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨_, ⟨_, hx, rfl⟩, flip_flip s x.1⟩))

/-- The points of a family with changed signs. -/
theorem mem_flipFamily (σ : PBordSimplex r (n - j) n K l) (s : Finset (Fin r))
    (x : Total r n l) : x ∈ (flipFamily σ s).M ↔ (flip s x.1, x.2) ∈ σ.M :=
  Iff.rfl

variable {I : ∀ d : Fin n, IntSimplex (K d) l}

/-- The graph of a structured simplex lies in the orthant when each point does. -/
theorem pos_of_graphInf {σ : StrSimplex (EuclideanSpace ℝ (Fin (n - j)))
    E r (n - j) n K l}
    (h : ∀ z ∈ σ.graphInf, ∀ p < c, 0 < z.1.1.1 p) {x : Total r n l} (hx : x ∈ σ.M) (p : Fin r)
    (hp : (p : ℕ) < c) : 0 < x.1 p := by
  have := h _ ⟨⟨(x, 0), hx, Submodule.zero_mem _⟩, rfl⟩ p hp
  simpa [Total.toInf, extendZero, p.2] using this

/-- **A positive tuple is a stratum.** -/
theorem isBundleStratum_of_pos
    (q : StableStrTuple (EuclideanSpace ℝ (Fin (n - j)))
      E (n - j) n m K l)
    (hpos : ∀ β, ∀ z ∈ q.1.2 β, ∀ p < c, 0 < z.1.1.1 p) :
    IsBundleStratum c q.1.1 q.1.2 := by
  obtain ⟨⟨r, hσ⟩, hdisj⟩ := q.2
  choose σ hI hG using hσ
  have hsigma : ∀ β {x : Total r n l}, x ∈ (σ β).M → ∀ p : Fin r, (p : ℕ) < c → 0 < x.1 p :=
    fun β x hx p hp => pos_of_graphInf (fun z hz => hpos β z (hG β ▸ hz)) hx p hp
  let ι := {s : Finset (Fin r) // ∀ p ∈ s, (p : ℕ) < c}
  have hsign : ∀ β (s : ι) (x : Total r n l), x ∈ (flipFamily (σ β).toPBordSimplex s.1).M →
      ∀ p : Fin r, (p : ℕ) < c → (p ∈ s.1 ↔ x.1 p < 0) := by
    intro β s x hx p hp
    have := hsigma β hx p hp
    change 0 < flip s.1 x.1 p at this
    rw [flip_apply] at this
    split_ifs at this with h
    · exact ⟨fun _ => by linarith, fun _ => h⟩
    · exact ⟨fun h' => absurd h' h, fun h' => absurd this (not_lt.2 h'.le)⟩
  have hdisjM : ∀ β β' : Fin m, β ≠ β' → Disjoint (σ β).M (σ β').M := fun β β' h =>
    Set.disjoint_left.2 fun x hx hx' => Set.disjoint_left.1 (hdisj h)
      ⟨((x.toInf, (extendZero r (0 : Fin r → ℝ), (0 : Fin n → ℝ))),
        (σ β).total ⟨(x, 0), hx, Submodule.zero_mem _⟩),
        hG β ▸ ⟨⟨(x, 0), hx, Submodule.zero_mem _⟩, rfl⟩, rfl⟩
      ⟨((x.toInf, (extendZero r (0 : Fin r → ℝ), (0 : Fin n → ℝ))),
        (σ β').total ⟨(x, 0), hx', Submodule.zero_mem _⟩),
        hG β' ▸ ⟨⟨(x, 0), hx', Submodule.zero_mem _⟩, rfl⟩, rfl⟩
  have huniq : ∀ β β' (s s' : ι) (x : Total r n l),
      x ∈ (flipFamily (σ β).toPBordSimplex s.1).M →
      x ∈ (flipFamily (σ β').toPBordSimplex s'.1).M → s = s' ∧ β = β' := by
    intro β β' s s' x hx hx'
    obtain rfl : s = s' := Subtype.ext (Finset.ext fun p => by
      by_cases hp : (p : ℕ) < c
      · rw [hsign β s x hx p hp, hsign β' s' x hx' p hp]
      · exact ⟨fun h => absurd (s.2 p h) hp, fun h => absurd (s'.2 p h) hp⟩)
    exact ⟨rfl, by_contra fun h => Set.disjoint_left.1 (hdisjM β β' h) hx hx'⟩
  have hex : ∀ β, ∃ τ : PBordSimplex r (n - j) n K l, τ.I = q.1.1 ∧
      τ.M = ⋃ s : ι, (flipFamily (σ β).toPBordSimplex s.1).M := fun β =>
    PBordSimplex.exists_iUnion q.1.1 _ (fun _ => hI β) fun s s' h =>
      Set.disjoint_left.2 fun x hx hx' => h (huniq β β s s' x hx hx').1
  choose τ hτI hτM using hex
  refine ⟨r, τ, fun β β' h => ?_, fun β => ⟨hτI β, fun x hx p hp => ?_, ?_⟩⟩
  · show Disjoint (τ β).M (τ β').M
    rw [hτM, hτM]
    exact Set.disjoint_iUnion_left.2 fun s => Set.disjoint_iUnion_right.2 fun s' =>
      Set.disjoint_left.2 fun x hx hx' => h (huniq β β' s s' x hx hx').2
  · rw [hτM] at hx ⊢
    obtain ⟨s, hs⟩ := Set.mem_iUnion.1 hx
    refine Set.mem_iUnion.2 ⟨⟨if p ∈ s.1 then s.1.erase p else insert p s.1, fun a ha => ?_⟩, ?_⟩
    · split_ifs at ha
      · exact s.2 a (Finset.mem_of_mem_erase ha)
      · rcases Finset.mem_insert.1 ha with rfl | ha
        · exact hp
        · exact s.2 a ha
    · rw [mem_flipFamily] at hs ⊢
      convert hs using 2
      funext a
      rw [flip_apply, flip_apply]
      by_cases ha : a = p
      · subst ha
        by_cases hs' : a ∈ s.1 <;> simp [hs']
      · by_cases hs' : p ∈ s.1 <;> simp [hs', ha]
  have hmem : ∀ {x : Total r n l}, x ∈ (τ β).M → (∀ p : Fin r, (p : ℕ) < c → 0 ≤ x.1 p) →
      x ∈ (flipFamily (σ β).toPBordSimplex (⟨∅, by simp⟩ : ι).1).M := by
    intro x hx hge
    rw [hτM] at hx
    obtain ⟨s, hs⟩ := Set.mem_iUnion.1 hx
    have : s = ⟨∅, by simp⟩ := Subtype.ext (Finset.eq_empty_of_forall_notMem fun p hp =>
      not_lt.2 (hge p (s.2 p hp)) ((hsign β s x hs p (s.2 p hp)).1 hp))
    exact this ▸ hs
  have h0 : (flipFamily (σ β).toPBordSimplex (⟨∅, by simp⟩ : ι).1).M = (σ β).M :=
    Set.ext fun x => by rw [mem_flipFamily, flip_empty]
  have hvert : ∀ x ∈ (σ β).M, verticalSpace (τ β).M x = verticalSpace (σ β).M x := fun x hx => by
    rw [hτM, PBordSimplex.verticalSpace_iUnion q.1.1
      (fun s : ι => flipFamily (σ β).toPBordSimplex s.1) (fun _ => hI β)
      (fun s s' h => Set.disjoint_left.2 fun x hx hx' => h (huniq β β s s' x hx hx').1)
      (⟨∅, by simp⟩ : ι) x (h0.symm ▸ hx), h0]
  have hmem' : ∀ q' : cornerBundle (τ β).M c, q'.1 ∈ verticalBundle (σ β).M := fun q' => by
    have := hmem q'.2.1.1 q'.2.2
    rw [h0] at this
    exact ⟨this, hvert _ this ▸ q'.2.1.2⟩
  refine ⟨fun q' => (σ β).total ⟨q'.1, hmem' q'⟩, (σ β).continuous_total.comp
    (Continuous.subtype_mk continuous_subtype_val _), fun x hx hge => ?_, ?_⟩
  · have hx' : x ∈ (σ β).M := h0 ▸ hmem hx hge
    refine ⟨(σ β).base ⟨x, hx'⟩, (LinearEquiv.ofEq _ _ (hvert x hx')).trans
      ((σ β).triv ⟨x, hx'⟩), fun q' hq => ?_⟩
    subst hq
    rfl
  · rw [← hG β]
    ext z
    constructor
    · rintro ⟨q', rfl⟩
      refine ⟨⟨q'.1, ⟨?_, (hvert _ q'.2.1).symm ▸ q'.2.2⟩,
        fun p hp => (hsigma β q'.2.1 p hp).le⟩, rfl⟩
      rw [hτM]
      refine Set.mem_iUnion.2 ⟨⟨∅, by simp⟩, ?_⟩
      rw [h0]
      exact q'.2.1
    · rintro ⟨q', rfl⟩
      exact ⟨⟨q'.1, hmem' q'⟩, rfl⟩

/-- **A stratum off the hyperplanes is a tuple.** -/
theorem exists_tuple_of_isBundleStratum
    {G : Fin m → Set (GraphInf (EuclideanSpace ℝ (Fin (n - j))) E n l)}
    (h : IsBundleStratum c I G) (hne : ∀ β, ∀ z ∈ G β, ∀ p < c, z.1.1.1 p ≠ 0) :
    ∃ q : StableStrTuple (EuclideanSpace ℝ (Fin (n - j)))
      E (n - j) n m K l,
      q.1 = (I, G) := by
  obtain ⟨r, σ, hdisj, hσ⟩ := h
  suffices hex : ∀ β, ∃ τ : StrSimplex (EuclideanSpace ℝ (Fin (n - j)))
      E r (n - j) n K l,
      τ.I = I ∧ τ.graphInf = G β ∧ τ.M ⊆ (σ β).M by
    choose τ hI hG hsub using hex
    refine ⟨⟨(I, G), ⟨r, fun β => ⟨τ β, hI β, hG β⟩⟩, fun β β' hne' => ?_⟩, rfl⟩
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨z, hz, rfl⟩ ⟨z', hz', he⟩
    obtain ⟨q₁, rfl⟩ := (hG β ▸ hz : z ∈ (τ β).graphInf)
    obtain ⟨q₂, rfl⟩ := (hG β' ▸ hz' : z' ∈ (τ β').graphInf)
    have e : q₂.1.1 = q₁.1.1 := Total.toInf_injective he
    exact Set.disjoint_left.1 (hdisj hne') (hsub β q₁.2.1) (e ▸ hsub β' q₂.2.1)
  intro β
  obtain ⟨hI, hsym, F, hF, hlin, hG⟩ := hσ β
  let M := (σ β).M
  let W : Set (Ambient r n l) := {e | ∀ p : Fin r, (p : ℕ) < c → 0 < e.1 p}
  let C : Set (Total r n l) := {x | ∀ p : Fin r, (p : ℕ) < c → 0 ≤ x.1 p}
  have hW : IsOpen W := by
    simp only [W, Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun p => isOpen_iInter_of_finite fun _ =>
      isOpen_lt continuous_const ((continuous_apply p).comp continuous_fst)
  have hC : IsClosed C := by
    simp only [C, Set.ofPred_forall]
    exact isClosed_iInter fun p => isClosed_iInter fun _ =>
      isClosed_le continuous_const ((continuous_apply p).comp continuous_fst)
  have hlt : ∀ x ∈ M, x ∈ C → x.toAmbient ∈ W := fun x hx hxC p hp => by
    refine lt_of_le_of_ne (hxC p hp) fun h => ?_
    have hz : (((x.toInf, (extendZero r (0 : Fin r → ℝ), (0 : Fin n → ℝ))),
        F ⟨(x, 0), ⟨hx, Submodule.zero_mem _⟩, hxC⟩) :
          GraphInf (EuclideanSpace ℝ (Fin (n - j))) E n l) ∈ G β :=
      hG ▸ ⟨⟨(x, 0), ⟨hx, Submodule.zero_mem _⟩, hxC⟩, rfl⟩
    exact hne β _ hz p hp (by simpa [Total.toInf, Total.toAmbient, extendZero, p.2] using h.symm)
  have heq : Total.toAmbient '' M ∩ W = Total.toAmbient '' (M ∩ C) ∩ W := by
    ext e
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hxW⟩
      exact ⟨⟨x, ⟨hx, fun p hp => (hxW p hp).le⟩, rfl⟩, hxW⟩
    · rintro ⟨⟨x, hx, rfl⟩, hxW⟩
      exact ⟨⟨x, hx.1, rfl⟩, hxW⟩
  let τ₀ : PBordSimplex r (n - j) n K l :=
    { I := (σ β).I
      M := M ∩ C
      subset_box := fun x hx => (σ β).subset_box x hx.1
      isBounded := (σ β).isBounded.subset (Set.image_mono Set.inter_subset_left)
      isClosed := fun x hx hbox =>
        ⟨(σ β).isClosed x (closure_mono Set.inter_subset_left hx) hbox,
          closure_minimal Set.inter_subset_right hC hx⟩
      proper := fun B hB hBc => by
        rw [show M ∩ C ∩ Prod.snd ⁻¹' B = (M ∩ Prod.snd ⁻¹' B) ∩ C from Set.inter_right_comm _ _ _]
        exact ((σ β).proper B hB hBc).inter_right hC
      submersion := fun x hx =>
        ((σ β).submersion x hx.1).congr_inter hW (hlt x hx.1 hx.2) heq
      cut_submersive := fun i t x hx h1 h2 =>
        ((σ β).cut_submersive i t x hx.1 h1 h2).congr_inter hW (hlt x hx.1 hx.2) heq }
  have hvert : ∀ x ∈ τ₀.M, verticalSpace τ₀.M x = verticalSpace M x := fun x hx =>
    (verticalSpace_congr_inter hW (hlt x hx.1 hx.2) heq).symm
  choose a e he using fun x : τ₀.M => hlin x.1 x.2.1 x.2.2
  let φ : verticalBundle τ₀.M → cornerBundle M c := fun q' =>
    ⟨q'.1, ⟨q'.2.1.1, hvert _ q'.2.1 ▸ q'.2.2⟩, q'.2.1.2⟩
  let φ₀ : τ₀.M → cornerBundle M c := fun x =>
    ⟨(x.1, 0), ⟨x.2.1, Submodule.zero_mem _⟩, x.2.2⟩
  have hφ₀ : Continuous φ₀ := Continuous.subtype_mk
    (continuous_subtype_val.prodMk continuous_const) _
  have hbase : (fun x : τ₀.M => a x) = fun x => (F (φ₀ x)).proj :=
    funext fun x => by rw [he x (φ₀ x) rfl]
  have hproj : Continuous fun t : TotalSpace (EuclideanSpace ℝ (Fin (n - j)))
      E => t.proj :=
    FiberBundle.continuous_proj _ _
  let τ := StrSimplex.ofContinuous (F := EuclideanSpace ℝ (Fin (n - j)))
    (E := E) τ₀ a
    (by
      show Continuous fun x => a x
      rw [hbase]
      exact hproj.comp (hF.comp hφ₀))
    (fun x => (LinearEquiv.ofEq _ _ (hvert x.1 x.2)).trans (e x))
    ((hF.comp (Continuous.subtype_mk continuous_subtype_val _ : Continuous φ)).congr fun q' =>
      he ⟨q'.1.1, q'.2.1⟩ (φ q') rfl)
  refine ⟨τ, hI, ?_, Set.inter_subset_left⟩
  rw [hG]
  ext z
  constructor
  · rintro ⟨q', rfl⟩
    exact ⟨φ q', Prod.ext rfl (he ⟨q'.1.1, q'.2.1⟩ (φ q') rfl)⟩
  · rintro ⟨q', rfl⟩
    refine ⟨⟨q'.1, ⟨q'.2.1.1, q'.2.2⟩, (hvert _ ⟨q'.2.1.1, q'.2.2⟩).symm ▸ q'.2.1.2⟩, ?_⟩
    exact Prod.ext rfl (he ⟨q'.1.1, q'.2.1.1, q'.2.2⟩ q' rfl).symm

end CobordismSingularities.Constancy
