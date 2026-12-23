/-
The net of all operators on finite sets of one-sided points.
-/
import Canon.Lemmas.ConformalNet.IntervalRange
import Canon.Lemmas.ConformalNet.SmallNets
import Canon.Lemmas.VonNeumann.EllTwoSplit

/-!
# The net of one-sided points

A site of an interval is one of its points together with a side that lies in the interval. The
interval gets all operators on `ℓ²` of the finite sets of its sites; an embedding moves the sites
and a reflection transposes. Two intervals that meet in an end share no site, and the sites of two
intervals that cover a third exhaust its sites. The spaces are not separable and the maps do not
depend continuously on the embedding.

## Main definitions

* `ConformalNet.PairNet.Site`: the sites of an interval.
* `ConformalNet.PairNet.site`: the map of sites of an embedding.
* `ConformalNet.PairNet.split`: finite sets of a type split along an injection into it.
* `ConformalNet.PairNet.net`: the net.
-/

open GroupVonNeumann VonNeumannAlgebra Filter Topology Set
open VonNeumannAlgebra.EllTwo

noncomputable section

namespace ConformalNet.PairNet

open scoped Classical

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar

open SmallNets (reverses)

/-- A point of the interval with a side, `true` for the right one, that lies in the interval. -/
def Site (K : Interval) : Type :=
  {p : K.carrier × Bool // (p.2 = true → (p.1 : ℝ) < K.hi) ∧ (p.2 = false → K.lo < (p.1 : ℝ))}

variable {I J K : Interval}

theorem Site.ext {p q : Site K} (h : (p.1.1 : ℝ) = q.1.1) (h' : p.1.2 = q.1.2) : p = q :=
  Subtype.ext (Prod.ext (Subtype.ext h) h')

/-- The sides move with the embedding. -/
theorem site_mem (f : Interval.Emb I J) (p : Site I) :
    ((xor p.1.2 (reverses f)) = true → (f p.1.1 : ℝ) < J.hi) ∧
      ((xor p.1.2 (reverses f)) = false → J.lo < (f p.1.1 : ℝ)) := by
  obtain ⟨⟨x, b⟩, hb, hb'⟩ := p
  have hlo : ∀ h : I.lo < (x : ℝ), (⟨I.lo, I.lo_mem⟩ : I.carrier) < x := fun h => h
  have hhi : ∀ h : (x : ℝ) < I.hi, x < (⟨I.hi, I.hi_mem⟩ : I.carrier) := fun h => h
  by_cases hf : f.IsPreserving
  · rw [SmallNets.reverses_eq_false hf]
    cases b
    · exact ⟨by simp, fun _ => (f _).2.1.trans_lt (hf (hlo (hb' rfl)))⟩
    · exact ⟨fun _ => lt_of_lt_of_le (hf (hhi (hb rfl))) (f _).2.2, by simp⟩
  · rw [SmallNets.reverses_eq_true hf]
    have ha := (Interval.Emb.not_isPreserving_iff f).1 hf
    cases b
    · exact ⟨fun _ => lt_of_lt_of_le (ha (hlo (hb' rfl))) (f _).2.2, by simp⟩
    · exact ⟨by simp, fun _ => (f _).2.1.trans_lt (ha (hhi (hb rfl)))⟩

/-- The map of sites of an embedding. -/
def site (f : Interval.Emb I J) (p : Site I) : Site J :=
  ⟨(f p.1.1, xor p.1.2 (reverses f)), site_mem f p⟩

theorem site_injective (f : Interval.Emb I J) : Function.Injective (site f) := fun p q h => by
  have hf : Function.Injective f.toFun :=
    f.isPreserving_or_strictAnti.elim (fun h => h.injective) fun h => h.injective
  have h1 : f p.1.1 = f q.1.1 := congrArg (fun r : Site J => r.1.1) h
  have h2 : xor p.1.2 (reverses f) = xor q.1.2 (reverses f) :=
    congrArg (fun r : Site J => r.1.2) h
  refine Site.ext (congrArg Subtype.val (hf h1)) ?_
  revert h2
  cases p.1.2 <;> cases q.1.2 <;> cases reverses f <;> simp

theorem site_id (p : Site I) : site (Interval.Emb.id I) p = p :=
  Site.ext rfl (by simp [site, SmallNets.reverses_id])

theorem site_comp (g : Interval.Emb J K) (f : Interval.Emb I J) (p : Site I) :
    site (g.comp f) p = site g (site f p) :=
  Site.ext rfl (by simp [site, SmallNets.reverses_comp, Bool.xor_comm (reverses g)])

/-- The image of the sites: the sites of the image segment. -/
theorem mem_range_site (f : Interval.Emb I J) {c d : ℝ} (hr : f.range = Icc c d) (q : Site J) :
    q ∈ Set.range (site f) ↔ (q.1.1 : ℝ) ∈ Icc c d ∧
      (q.1.2 = true → (q.1.1 : ℝ) < d) ∧ (q.1.2 = false → c < (q.1.1 : ℝ)) := by
  have hcd : ∀ x, (f x : ℝ) ∈ Icc c d := fun x => hr ▸ ⟨x, rfl⟩
  have hne : c ≤ d := (hcd ⟨I.lo, I.lo_mem⟩).1.trans (hcd ⟨I.lo, I.lo_mem⟩).2
  obtain ⟨u, hu⟩ : c ∈ f.range := hr ▸ left_mem_Icc.2 hne
  obtain ⟨v, hv⟩ : d ∈ f.range := hr ▸ right_mem_Icc.2 hne
  change (f u : ℝ) = c at hu
  change (f v : ℝ) = d at hv
  constructor
  · rintro ⟨p, rfl⟩
    refine ⟨hcd _, fun hb => ?_, fun hb => ?_⟩
    · refine lt_of_le_of_ne (hcd _).2 fun he => ?_
      rcases f.isPreserving_or_strictAnti with hf | hf
      · rw [show (site f p).1.2 = p.1.2 by simp [site, SmallNets.reverses_eq_false hf]] at hb
        exact absurd he (ne_of_lt (lt_of_lt_of_le (hf (show p.1.1 < ⟨I.hi, I.hi_mem⟩ from p.2.1 hb))
          (hcd _).2))
      · have hf' := (Interval.Emb.not_isPreserving_iff f).2 hf
        rw [show (site f p).1.2 = !p.1.2 by simp [site, SmallNets.reverses_eq_true hf'],
          Bool.not_eq_true'] at hb
        exact absurd he (ne_of_lt (lt_of_lt_of_le (hf (show ⟨I.lo, I.lo_mem⟩ < p.1.1 from p.2.2 hb))
          (hcd _).2))
    · refine lt_of_le_of_ne (hcd _).1 fun he => ?_
      rcases f.isPreserving_or_strictAnti with hf | hf
      · rw [show (site f p).1.2 = p.1.2 by simp [site, SmallNets.reverses_eq_false hf]] at hb
        exact absurd he (ne_of_lt ((hcd _).1.trans_lt
          (hf (show ⟨I.lo, I.lo_mem⟩ < p.1.1 from p.2.2 hb))))
      · have hf' := (Interval.Emb.not_isPreserving_iff f).2 hf
        rw [show (site f p).1.2 = !p.1.2 by simp [site, SmallNets.reverses_eq_true hf'],
          Bool.not_eq_false'] at hb
        exact absurd he (ne_of_lt ((hcd _).1.trans_lt
          (hf (show p.1.1 < ⟨I.hi, I.hi_mem⟩ from p.2.1 hb))))
  · rintro ⟨hq, hqd, hqc⟩
    obtain ⟨x, hx⟩ : (q.1.1 : ℝ) ∈ f.range := hr ▸ hq
    change (f x : ℝ) = q.1.1 at hx
    have key : ∀ b : Bool, (b = true → (x : ℝ) ≠ I.hi) → (b = false → (x : ℝ) ≠ I.lo) →
        xor b (reverses f) = q.1.2 → q ∈ Set.range (site f) := fun b h1 h2 hb =>
      ⟨⟨(x, b), fun h => lt_of_le_of_ne x.2.2 (h1 h), fun h => lt_of_le_of_ne x.2.1 (h2 h).symm⟩,
        Site.ext hx hb⟩
    refine key (xor q.1.2 (reverses f)) ?_ ?_ (by cases q.1.2 <;> cases reverses f <;> rfl)
    · intro hb he
      rcases f.isPreserving_or_strictAnti with hf | hf
      · rw [SmallNets.reverses_eq_false hf, Bool.xor_false] at hb
        exact absurd (hx ▸ hqd hb) (not_lt.2 (hv ▸ hf.monotone (show v ≤ x from v.2.2.trans_eq he.symm)))
      · rw [SmallNets.reverses_eq_true ((Interval.Emb.not_isPreserving_iff f).2 hf),
          Bool.xor_true, Bool.not_eq_true'] at hb
        exact absurd (hx ▸ hqc hb) (not_lt.2 (hu ▸ hf.antitone (show u ≤ x from u.2.2.trans_eq he.symm)))
    · intro hb he
      rcases f.isPreserving_or_strictAnti with hf | hf
      · rw [SmallNets.reverses_eq_false hf, Bool.xor_false] at hb
        exact absurd (hx ▸ hqc hb) (not_lt.2 (hu ▸ hf.monotone (show x ≤ u from he.trans_le u.2.1)))
      · rw [SmallNets.reverses_eq_true ((Interval.Emb.not_isPreserving_iff f).2 hf),
          Bool.xor_true, Bool.not_eq_false'] at hb
        exact absurd (hx ▸ hqd hb) (not_lt.2 (hv ▸ hf.antitone (show x ≤ v from he.trans_le v.2.1)))

/-! ### Finite sets along an injection -/

variable {S T U : Type}

/-- The part of a finite set in the image of an injection. -/
def pull (φ : S → T) (hφ : Function.Injective φ) (s : Finset T) : Finset S :=
  s.preimage φ hφ.injOn

/-- Two finite sets agree outside the image of a map. -/
def Agree (φ : S → T) (s t : Finset T) : Prop := ∀ p ∉ Set.range φ, (p ∈ s ↔ p ∈ t)

/-- A finite set of the target is one of the source and one of the rest. -/
def split (φ : S → T) (hφ : Function.Injective φ) :
    Finset S × Finset {p : T // p ∉ Set.range φ} ≃ Finset T where
  toFun a := a.1.map ⟨φ, hφ⟩ ∪ a.2.map (Function.Embedding.subtype _)
  invFun s := (pull φ hφ s, s.subtype _)
  left_inv a := by
    refine Prod.ext ?_ ?_
    · ext x
      simp only [pull, Finset.mem_preimage, Finset.mem_union, Finset.mem_map]
      constructor
      · rintro (⟨y, hy, hxy⟩ | ⟨y, -, hy⟩)
        · rwa [← hφ hxy]
        · exact absurd ⟨x, hy.symm⟩ y.2
      · exact fun h => Or.inl ⟨x, h, rfl⟩
    · ext ⟨x, hx⟩
      simp only [Finset.mem_subtype, Finset.mem_union, Finset.mem_map]
      constructor
      · rintro (⟨y, -, hy⟩ | ⟨y, hy, hxy⟩)
        · exact absurd ⟨y, hy⟩ hx
        · rwa [← show y = ⟨x, hx⟩ from Subtype.ext hxy]
      · exact fun h => Or.inr ⟨⟨x, hx⟩, h, rfl⟩
  right_inv s := by
    ext x
    simp only [Finset.mem_union, Finset.mem_map, Finset.mem_subtype, pull, Finset.mem_preimage]
    constructor
    · rintro (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩) <;> exact hy
    · intro hx
      by_cases h : x ∈ Set.range φ
      · obtain ⟨y, rfl⟩ := h
        exact Or.inl ⟨y, hx, rfl⟩
      · exact Or.inr ⟨⟨x, h⟩, hx, rfl⟩

theorem split_symm_snd_eq_iff (φ : S → T) (hφ : Function.Injective φ) (s t : Finset T) :
    ((split φ hφ).symm s).2 = ((split φ hφ).symm t).2 ↔ Agree φ s t := by
  simp [split, Agree, Finset.ext_iff]

theorem entry_amp_split (φ : S → T) (hφ : Function.Injective φ)
    (x : GroupL2 (Finset S) →L[ℂ] GroupL2 (Finset S)) (s t : Finset T) :
    entry (amp (split φ hφ) x) s t =
      if Agree φ s t then entry x (pull φ hφ s) (pull φ hφ t) else 0 := by
  rw [entry_amp]
  exact if_congr (split_symm_snd_eq_iff φ hφ s t) rfl rfl

theorem agree_comm {φ : S → T} {s t : Finset T} : Agree φ s t ↔ Agree φ t s :=
  forall₂_congr fun _ _ => iff_comm

/-- Agreement outside the image of a composite. -/
theorem agree_comp_iff (φ : S → T) (ψ : T → U) (hψ : Function.Injective ψ) (s t : Finset U) :
    Agree (ψ ∘ φ) s t ↔ Agree ψ s t ∧ Agree φ (pull ψ hψ s) (pull ψ hψ t) := by
  constructor
  · refine fun h => ⟨fun p hp => h p fun ⟨a, ha⟩ => hp ⟨φ a, ha⟩, fun p hp => ?_⟩
    simpa [pull] using h (ψ p) fun ⟨a, ha⟩ => hp ⟨a, hψ ha⟩
  · rintro ⟨h1, h2⟩ p hp
    by_cases h : p ∈ Set.range ψ
    · obtain ⟨a, rfl⟩ := h
      simpa [pull] using h2 a fun ⟨b, hb⟩ => hp ⟨b, congrArg ψ hb⟩
    · exact h1 p h

/-! ### The net -/

/-- The space of an interval. -/
abbrev Space (K : Interval) : Type := GroupL2 (Finset (Site K))

/-- The algebra of an interval. -/
def alg (K : Interval) : VonNeumannAlgCat.{0} :=
  { space := Space K, alg := allOperators (Space K) }

/-- An operator or its transpose. -/
def orient {X : Type} (r : Bool) : (GroupL2 X →L[ℂ] GroupL2 X) →ₗ[ℂ] (GroupL2 X →L[ℂ] GroupL2 X) :=
  if r then transpose (conj X) else LinearMap.id

theorem entry_orient {X : Type} (r : Bool) (x : GroupL2 X →L[ℂ] GroupL2 X) (a b : X) :
    entry (orient r x) a b = if r then entry x b a else entry x a b := by
  cases r
  · rfl
  · exact entry_transpose x a b

theorem norm_orient_le {X : Type} (r : Bool) (x : GroupL2 X →L[ℂ] GroupL2 X) :
    ‖orient r x‖ ≤ ‖x‖ := by
  cases r
  · exact le_rfl
  · exact norm_transpose_le x

/-- The operator of an embedding. -/
def op (f : Interval.Emb I J) (x : Space I →L[ℂ] Space I) : Space J →L[ℂ] Space J :=
  amp (split (site f) (site_injective f)) (orient (reverses f) x)

theorem entry_op (f : Interval.Emb I J) (x : Space I →L[ℂ] Space I) (s t : Finset (Site J)) :
    entry (op f x) s t = if Agree (site f) s t then
      entry (orient (reverses f) x) (pull (site f) (site_injective f) s)
        (pull (site f) (site_injective f) t) else 0 :=
  entry_amp_split _ _ _ s t

theorem op_id (x : Space I →L[ℂ] Space I) : op (Interval.Emb.id I) x = x := ext_entry fun s t => by
  have hA : Agree (site (Interval.Emb.id I)) s t := fun p hp => absurd ⟨p, site_id p⟩ hp
  have hp : ∀ u : Finset (Site I), pull (site (Interval.Emb.id I)) (site_injective _) u = u :=
    fun u => by ext p; simp [pull, site_id]
  rw [entry_op, if_pos hA, hp, hp, SmallNets.reverses_id]
  exact entry_orient false x s t

theorem op_comp (g : Interval.Emb J K) (f : Interval.Emb I J) (x : Space I →L[ℂ] Space I) :
    op (g.comp f) x = op g (op f x) := ext_entry fun s t => by
  have hs : site (g.comp f) = site g ∘ site f := funext fun p => site_comp g f p
  have hp : ∀ u, pull (site (g.comp f)) (site_injective _) u =
      pull (site f) (site_injective f) (pull (site g) (site_injective g) u) := fun u => by
    ext p; simp [pull, site_comp]
  rw [entry_op, entry_op, hp, hp, hs, SmallNets.reverses_comp]
  by_cases h1 : Agree (site g) s t
  · rw [if_pos h1, entry_orient (reverses g), entry_op, entry_op]
    by_cases h2 : Agree (site f) (pull (site g) (site_injective g) s)
        (pull (site g) (site_injective g) t)
    · rw [if_pos ((agree_comp_iff _ _ (site_injective g) s t).2 ⟨h1, h2⟩), if_pos h2,
        if_pos (agree_comm.1 h2), entry_orient, entry_orient, entry_orient]
      cases reverses g <;> cases reverses f <;> rfl
    · rw [if_neg fun h => h2 ((agree_comp_iff _ _ (site_injective g) s t).1 h).2, if_neg h2,
        if_neg fun h => h2 (agree_comm.1 h), ite_self]
  · rw [if_neg fun h => h1 ((agree_comp_iff _ _ (site_injective g) s t).1 h).1, if_neg h1]

theorem op_one (f : Interval.Emb I J) : op f 1 = 1 := by
  rw [op]
  cases reverses f
  · exact map_one (amp _)
  · exact (congrArg (amp _) (transpose_one conj_conj)).trans (map_one (amp _))

theorem op_star (f : Interval.Emb I J) (x : Space I →L[ℂ] Space I) :
    op f (star x) = star (op f x) := by
  rw [op, op, ← map_star]
  cases reverses f
  · rfl
  · exact congrArg (amp _) (transpose_star conj_conj x)

theorem op_mul (f : Interval.Emb I J) (hf : f.IsPreserving) (x y : Space I →L[ℂ] Space I) :
    op f (x * y) = op f x * op f y := by
  rw [op, op, op, ← map_mul, SmallNets.reverses_eq_false hf]
  rfl

theorem op_mul_rev (f : Interval.Emb I J) (hf : ¬ f.IsPreserving) (x y : Space I →L[ℂ] Space I) :
    op f (x * y) = op f y * op f x := by
  rw [op, op, op, ← map_mul, SmallNets.reverses_eq_true hf]
  exact congrArg (amp _) (transpose_mul conj_conj x y)

theorem op_injective (f : Interval.Emb I J) : Function.Injective (op f) := fun x y h => by
  refine ext_entry fun a b => ?_
  have h' := amp_injective _ h
  have e1 := congrArg (fun T => entry T a b) h'
  have e2 := congrArg (fun T => entry T b a) h'
  simp only [entry_orient] at e1 e2
  cases hr : reverses f <;> simp [hr] at e1 e2
  exacts [e1, e2]

theorem norm_op_le (f : Interval.Emb I J) (x : Space I →L[ℂ] Space I) : ‖op f x‖ ≤ ‖x‖ :=
  (norm_amp_le _ _).trans (norm_orient_le _ _)

theorem tendsto_entry_op (f : Interval.Emb I J) (s t : Finset (Site J))
    (x : (allOperators (Space I)).toStarSubalgebra) :
    Tendsto (fun y : (allOperators (Space I)).toStarSubalgebra => entry (op f y.1) s t)
      (comap toWOT (𝓝 (toWOT x))) (𝓝 (entry (op f x.1) s t)) := by
  simp only [entry_op, entry_orient]
  split_ifs
  exacts [tendsto_entry _ _ x, tendsto_entry _ _ x, tendsto_const_nhds]

/-- The map of an embedding. -/
def map (f : Interval.Emb I J) : (alg I).Elements →ₗ[ℂ] (alg J).Elements where
  toFun x := ⟨op f x.1, mem_allOperators _⟩
  map_add' x y := Subtype.ext
    ((congrArg (amp _) (map_add (orient (reverses f)) x.1 y.1)).trans (map_add (amp _) _ _))
  map_smul' c x := Subtype.ext
    ((congrArg (amp _) (map_smul (orient (reverses f)) c x.1)).trans (map_smul (amp _) _ _))

/-- The net of one-sided points. -/
def net : Net where
  alg := alg
  map := map
  map_one f := Subtype.ext (op_one f)
  map_star f x := Subtype.ext (op_star f x.1)
  map_mul f hf x y := Subtype.ext (op_mul f hf x.1 y.1)
  map_mul_rev f hf x y := Subtype.ext (op_mul_rev f hf x.1 y.1)
  map_normal f := isNormalMap_of_entry _ (fun x => norm_op_le f x.1) (tendsto_entry_op f)
  map_injective f _ _ h := Subtype.ext (op_injective f (congrArg Subtype.val h))
  map_id _ x := Subtype.ext (op_id x.1)
  map_comp g f x := Subtype.ext (op_comp g f x.1)

end ConformalNet.PairNet
