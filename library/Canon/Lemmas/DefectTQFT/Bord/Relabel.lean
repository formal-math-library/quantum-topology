/-
Changing the data of two complexes on a subcomplex fixed by an isomorphism, and cones on links.
-/
import Canon.Lemmas.DefectTQFT.Bord.SphereCone

/-!
# Relabelling and cones on links

The closed star of a vertex is a cone on the link, except that a simplex missing the vertex may
lie in a stratum of its own.

* `DefectTQFT.StratifiedComplex.exists_iso_of_agree`: an isomorphism that fixes some simplices
  remains one when the data on those simplices are changed in the same way in both complexes.
* `DefectTQFT.StratifiedComplex.coneOver K a ℓ`: the cone on a complex, its strata continuing to
  the apex `a`, which gets the label `ℓ`.
* `DefectTQFT.StratifiedComplex.exists_iso_coneOver`: coning an isomorphism.
-/

open Finset

noncomputable section

universe u

namespace DefectTQFT.StratifiedComplex

variable {n c : ℕ} {L : Fin (n + 1) → Type u}

/-- Complexes with the same simplices have the same points. -/
theorem points_eq_of_faces_eq {P Q : StratifiedComplex L c} (h : P.faces = Q.faces) :
    P.points = Q.points := by
  have key : ∀ {A B : StratifiedComplex L c}, A.faces ⊆ B.faces → A.points ⊆ B.points :=
    fun {A B} hAB x hx => mem_points_of_mem_faces (hAB hx.2.2.1) hx.1
      (fun _ hv => eq_zero_of_support_subset ⟨x, hx⟩ subset_rfl hv)
      (sum_eq_one A ⟨x, hx⟩ (filter_subset _ _) subset_rfl)
  exact (key h.subset).antisymm (key h.symm.subset)

/-- Complexes with the same simplices have the same simplex at a point. -/
theorem support_congr {P Q : StratifiedComplex L c} (h : P.faces = Q.faces) (w : ℕ → ℝ) :
    P.support w = Q.support w := by
  ext v
  rw [mem_support, mem_support, mem_vertexFinset, mem_vertexFinset]
  show {v} ∈ P.faces ∧ _ ↔ {v} ∈ Q.faces ∧ _
  rw [h]

/-- The marking by the identity keeps the weights on the marked set. -/
theorem markPoint_id (s : Finset ℕ) (w : ℕ → ℝ) :
    markPoint id s w = fun v => if v ∈ s then w v else 0 := by
  funext v
  by_cases hv : v ∈ s <;> simp [markPoint, filter_eq', hv]

/-- A marked simplex fixed by an isomorphism is a simplex of both complexes, with equal labels,
and the points on it keep their coordinates. -/
theorem Iso.Fixes.image_data {P Q : StratifiedComplex L c} {e : Iso P Q} {B : Set (Finset ℕ)}
    {f g : ℕ → ℕ} (he : e.Fixes B f g) {t : Finset ℕ} (ht : t ∈ B) (hne : t.Nonempty)
    (hf : Set.InjOn f t) :
    t.image f ∈ P.faces ∧ Q.label (t.image g) = P.label (t.image f) ∧
      ∀ y : P.Space, P.support y.1 ⊆ t.image f →
        (e.toHomeomorph y).1 = markPoint g t fun v => y.1 (f v) := by
  classical
  have hpos : (0 : ℝ) < (t.card : ℝ)⁻¹ := inv_pos.2 (by exact_mod_cast hne.card_pos)
  obtain ⟨z, hz, hz'⟩ := he t ht (fun _ => (t.card : ℝ)⁻¹) (fun _ => hpos.le)
    (by rw [sum_const, nsmul_eq_mul, mul_inv_cancel₀ (by exact_mod_cast hne.card_pos.ne')])
  have hsupp : ∀ {R : StratifiedComplex L c} {m : ℕ → ℕ} (x : R.Space),
      x.1 = markPoint m t (fun _ => (t.card : ℝ)⁻¹) → R.support x.1 = t.image m := fun x hx => by
    ext q
    rw [← ne_zero_iff_mem_support, hx, markPoint, mem_image]
    refine ⟨fun hne' => ?_, fun ⟨p, hp, hpq⟩ => ne_of_gt
      (sum_pos (fun _ _ => hpos) ⟨p, mem_filter.2 ⟨hp, hpq⟩⟩)⟩
    obtain ⟨p, hp, -⟩ := exists_ne_zero_of_sum_ne_zero hne'
    exact ⟨p, (mem_filter.1 hp).1, (mem_filter.1 hp).2⟩
  have hmem : t.image f ∈ P.faces := hsupp z hz ▸ z.2.2.2.1
  refine ⟨hmem, ?_, fun y hy => ?_⟩
  · have hl : Q.label (Q.support (e.toHomeomorph z).1) = P.label (P.support z.1) := e.labelAt_eq z
    rwa [hsupp z hz, hsupp _ hz'] at hl
  · obtain ⟨hy1, hy2⟩ := eq_markPoint_of_support y hmem hy hf
    obtain ⟨x, hx, hx'⟩ := he t ht _ (fun p => y.2.1 (f p)) hy2
    obtain rfl : y = x := Subtype.ext (hy1.trans hx.symm)
    exact hx'

/-- An isomorphism that fixes the simplices of `A` is one between complexes with the same
simplices whose data differ from those of its source and target only on `A`, where they agree. -/
theorem exists_iso_of_agree {P₀ Q₀ P Q : StratifiedComplex L c} (e₀ : Iso P₀ Q₀)
    (A : Set (Finset ℕ)) (hP : P.faces = P₀.faces) (hQ : Q.faces = Q₀.faces)
    (hPl : ∀ s ∉ A, P.label s = P₀.label s)
    (hPo : ∀ s ∉ A, P.IsTop s → P.orient s = P₀.orient s)
    (hQl : ∀ s ∉ A, Q.label s = Q₀.label s)
    (hQo : ∀ s ∉ A, Q.IsTop s → Q.orient s = Q₀.orient s)
    (hAl : ∀ s ∈ A, P.label s = Q.label s)
    (hAo : ∀ s ∈ A, P.IsTop s → P.orient s = Q.orient s)
    (hfix : e₀.Fixes A id id) :
    ∃ e : Iso P Q, ∀ B m m', e₀.Fixes B m m' → e.Fixes B m m' := by
  let iP : P.Space ≃ₜ P₀.Space := Homeomorph.setCongr (points_eq_of_faces_eq hP)
  let iQ : Q₀.Space ≃ₜ Q.Space := Homeomorph.setCongr (points_eq_of_faces_eq hQ.symm)
  let F : P.Space ≃ₜ Q.Space := iP.trans (e₀.toHomeomorph.trans iQ)
  have hiP : ∀ x, (iP x).1 = x.1 := fun _ => rfl
  have hiP' : ∀ x, (iP.symm x).1 = x.1 := fun _ => rfl
  have hiQ : ∀ y, (iQ y).1 = y.1 := fun _ => rfl
  have hiQ' : ∀ y, (iQ.symm y).1 = y.1 := fun _ => rfl
  have hF : ∀ x, (F x).1 = (e₀.toHomeomorph (iP x)).1 := fun _ => rfl
  have hsP : ∀ x : P.Space, P₀.support (iP x).1 = P.support x.1 := fun x =>
    support_congr hP.symm x.1
  have hsQ : ∀ x : P.Space, Q₀.support (e₀.toHomeomorph (iP x)).1 = Q.support (F x).1 := fun x =>
    support_congr hQ.symm _
  -- a point on a simplex of `A` of either complex is fixed
  have hfix₁ : ∀ x : P.Space, ∀ s ∈ A, P.support x.1 ⊆ s → (F x).1 = x.1 := fun x s hs hx => by
    classical
    obtain ⟨y, hy, hy'⟩ := hfix s hs x.1 x.2.1 (by
      rw [← sum_eq_one P x (filter_subset _ _) (subset_refl (P.support x.1))]
      exact (sum_subset hx fun v _ hv => eq_zero_of_support_subset x subset_rfl hv).symm)
    have hm : markPoint id s x.1 = x.1 := by
      rw [markPoint_id]
      funext v
      split_ifs with hv
      · rfl
      · exact (eq_zero_of_support_subset x hx hv).symm
    rw [hm] at hy hy'
    rw [hF, show iP x = y from Subtype.ext hy.symm, hy']
  have hfix₂ : ∀ x : P.Space, Q.support (F x).1 ∈ A → (F x).1 = x.1 := fun x hs => by
    classical
    obtain ⟨y, hy, hy'⟩ := hfix _ hs (F x).1 (F x).2.1
      (sum_eq_one Q (F x) (filter_subset _ _) subset_rfl)
    have hm : markPoint id (Q.support (F x).1) (F x).1 = (F x).1 := by
      rw [markPoint_id]
      funext v
      split_ifs with hv
      · rfl
      · exact (eq_zero_of_support_subset (F x) subset_rfl hv).symm
    rw [hm] at hy hy'
    rw [← hy, show y = iP x from e₀.toHomeomorph.injective (Subtype.ext (hy'.trans (hF x))), hiP]
  have hmem : ∀ x : P.Space, Q.support (F x).1 ∈ A → Q.support (F x).1 = P.support x.1 :=
    fun x hs => by
      ext v
      rw [← ne_zero_iff_mem_support (F x), ← ne_zero_iff_mem_support x, hfix₂ x hs]
  have hmem' : ∀ x : P.Space, P.support x.1 ∈ A → Q.support (F x).1 = P.support x.1 :=
    fun x hs => by
      ext v
      rw [← ne_zero_iff_mem_support (F x), ← ne_zero_iff_mem_support x, hfix₁ x _ hs subset_rfl]
  refine ⟨{
    toHomeomorph := F
    isPL := fun x => ?_
    isPL_symm := fun y => ?_
    labelAt_eq := fun x => ?_
    orientation_eq := ?_ }, fun B m m' h s hs w h0 h1 => ?_⟩
  · obtain ⟨u, hu, Af, hA⟩ := e₀.isPL (iP x)
    exact ⟨iP ⁻¹' u, iP.continuous.continuousAt.preimage_mem_nhds hu, Af,
      fun y hy => hA (iP y) hy⟩
  · obtain ⟨u, hu, Af, hA⟩ := e₀.isPL_symm (iQ.symm y)
    exact ⟨iQ.symm ⁻¹' u, iQ.symm.continuous.continuousAt.preimage_mem_nhds hu, Af,
      fun z hz => hA (iQ.symm z) hz⟩
  · show Q.label (Q.support (F x).1) = P.label (P.support x.1)
    by_cases hx : P.support x.1 ∈ A
    · rw [hmem' x hx]
      exact (hAl _ hx).symm
    · have hy : Q.support (F x).1 ∉ A := fun h => hx (hmem x h ▸ h)
      rw [hPl _ hx, hQl _ hy, ← hsP, ← hsQ]
      exact e₀.labelAt_eq (iP x)
  · intro s t k hs ht p hsT htT hps hpt hp h0 h0'
    by_cases hsA : s ∈ A
    · have hpp : ∀ a, (F (p a)).1 = (p a).1 := fun a => hfix₁ (p a) s hsA (hps a)
      obtain rfl : s = t := eq_of_subset_of_card_le (fun v hv => by
        by_contra hvt
        obtain ⟨a, ha⟩ := exists_ne_zero_of_frameDet_ne_zero h0 hv
        exact ha ((congrFun (hpp a) v).symm.trans
          (eq_zero_of_support_subset (F (p a)) (hpt a) hvt))) (by omega)
      simp only [hpp] at h0' ⊢
      rw [hAo s hsA hsT]
      exact mul_self_pos.2 (mul_ne_zero (by simp) h0')
    · -- the mean of the tuple lies inside both simplices
      have hk : 0 < k := hs ▸ card_pos.2 (nonempty_of_mem_faces hsT.mem_faces)
      have hk' : (0 : ℝ) < (k : ℝ)⁻¹ := by positivity
      obtain ⟨x, hx1, hx2⟩ := hp (fun _ => (k : ℝ)⁻¹)
        ⟨fun _ => hk'.le, by simp [(Nat.cast_pos.2 hk).ne']⟩
      have hfull : ∀ {R : StratifiedComplex L c} (q : Fin k → R.Space) (r : Finset ℕ)
          (hr : r.card = k) (z : R.Space), (∀ a, R.support (q a).1 ⊆ r) →
          z.1 = ∑ a, (k : ℝ)⁻¹ • (q a).1 → frameDet r hr (fun a => (q a).1) ≠ 0 →
          R.support z.1 = r := by
        intro R q r hr z hq hz hd
        ext v
        rw [← ne_zero_iff_mem_support, hz, Finset.sum_apply]
        refine ⟨fun h => by_contra fun hv => h (sum_eq_zero fun a _ => ?_), fun hv => ?_⟩
        · simp [eq_zero_of_support_subset (q a) (hq a) hv]
        · obtain ⟨a, ha⟩ := exists_ne_zero_of_frameDet_ne_zero hd hv
          exact (sum_pos' (fun b _ => mul_nonneg hk'.le ((q b).2.1 v))
            ⟨a, mem_univ a, mul_pos hk' (lt_of_le_of_ne ((q a).2.1 v) (Ne.symm ha))⟩).ne'
      have hxs : P.support x.1 = s := hfull p s hs x hps hx1 h0
      have hxt : Q.support (F x).1 = t := hfull (fun a => F (p a)) t ht (F x) hpt hx2 h0'
      have htA : t ∉ A := fun h => hsA (by
        rw [← hxs, ← hmem x (hxt.symm ▸ h), hxt]
        exact h)
      have top : ∀ {R R₀ : StratifiedComplex L c} {r : Finset ℕ},
          R.label r = R₀.label r → R.IsTop r → R₀.IsTop r :=
        fun hl ⟨σ, hσ, hc⟩ => ⟨σ, hl.symm.trans hσ, hc⟩
      rw [hPo s hsA hsT, hQo t htA htT]
      exact e₀.orientation_eq s t k hs ht (fun a => iP (p a)) (top (hPl s hsA) hsT)
        (top (hQl t htA) htT) (fun a => (hsP _).trans_subset (hps a))
        (fun a => (hsQ _).trans_subset (hpt a))
        (fun w hw => by
          obtain ⟨y, hy1, hy2⟩ := hp w hw
          exact ⟨iP y, hy1, hy2⟩) h0 h0'
  · obtain ⟨x, hx, hx'⟩ := h s hs w h0 h1
    exact ⟨iP.symm x, hx, hx'⟩

/-- The labels of the cone on `K` with apex `a`. -/
def coneLabel (K : StratifiedComplex L (c + 1)) (a : ℕ) (ℓ : Σ i, L i) (s : Finset ℕ) :
    Option (Σ i, L i) :=
  if s = {a} then some ℓ else K.label (s.erase a)

open Classical in
/-- The cone on `K` with apex `a`, meant to be no vertex of `K`: the strata of `K` continue to the
apex, which gets the label `ℓ`, and a top simplex has the sign of the simplex below it followed by
the apex. -/
def coneOver (K : StratifiedComplex L (c + 1)) (a : ℕ) (ℓ : Σ i, L i) (hℓ : c ≤ ℓ.1) :
    StratifiedComplex L c where
  label := coneLabel K a ℓ
  label_empty := by
    rw [coneLabel, if_neg (singleton_ne_empty a).symm, erase_empty]
    exact K.label_empty
  finite_faces := by
    refine ((insert a K.vertexFinset).powerset.finite_toSet).subset fun s hs => ?_
    simp only [Set.mem_ofPred_eq, coneLabel] at hs
    refine mem_coe.2 (mem_powerset.2 fun v hv => ?_)
    by_cases hva : v = a
    · simp [hva]
    · refine mem_insert_of_mem (subset_vertexFinset (s := s.erase a) ?_ (mem_erase.2 ⟨hva, hv⟩))
      split_ifs at hs with h
      · subst h
        exact absurd (mem_singleton.1 hv) hva
      · exact hs
  isSome_of_subset s t hs hts ht := by
    simp only [coneLabel] at hs ⊢
    split_ifs with h
    · simp
    · have hne : (t.erase a).Nonempty := by
        obtain ⟨v, hv, hva⟩ : ∃ v ∈ t, v ≠ a := by
          by_contra h'
          push Not at h'
          exact h (eq_singleton_iff_nonempty_unique_mem.2 ⟨ht, h'⟩)
        exact ⟨v, mem_erase.2 ⟨hva, hv⟩⟩
      rw [if_neg fun h' => h ?_] at hs
      · exact K.isSome_of_subset hs (erase_subset_erase a hts) hne
      · subst h'
        exact (subset_singleton_iff.1 hts).resolve_left ht.ne_empty
  card_le s x hx := by
    simp only [coneLabel] at hx
    split_ifs at hx with h
    · obtain rfl := Option.some_inj.1 hx
      rw [h, card_singleton]
      omega
    · have := K.card_le hx
      have := pred_card_le_card_erase (a := a) (s := s)
      omega
  orient := topOrient (coneLabel K a ℓ) c fun s =>
    if s = {a} then 1 else K.orient (s.erase a) * shuffleSign (s.erase a) {a}
  orient_eq_one := topOrient_eq_one _ _ _

section coneOver

variable {K : StratifiedComplex L (c + 1)} {a : ℕ} {ℓ : Σ i, L i} {hℓ : c ≤ ℓ.1}

theorem label_coneOver (s : Finset ℕ) :
    (coneOver K a ℓ hℓ).label s = if s = {a} then some ℓ else K.label (s.erase a) :=
  rfl

theorem mem_faces_coneOver {s : Finset ℕ} :
    s ∈ (coneOver K a ℓ hℓ).faces ↔ s = {a} ∨ s.erase a ∈ K.faces := by
  rw [mem_faces, label_coneOver]
  split_ifs with h <;> simp [h, mem_faces]

theorem orient_coneOver {s : Finset ℕ} (hs : (coneOver K a ℓ hℓ).IsTop s) (hne : s ≠ {a}) :
    (coneOver K a ℓ hℓ).orient s = K.orient (s.erase a) * shuffleSign (s.erase a) {a} :=
  (if_pos hs).trans (if_neg hne)

/-- The simplices below the apex are those of the base. -/
theorem mem_faces_coneOver_of_notMem {s : Finset ℕ} (hs : a ∉ s) :
    s ∈ (coneOver K a ℓ hℓ).faces ↔ s ∈ K.faces := by
  rw [mem_faces_coneOver, erase_eq_of_notMem hs]
  exact ⟨fun h => h.resolve_left fun h' => hs (by simp [h']), Or.inr⟩

/-- The cone is a cone at its apex. -/
theorem isConeAt_coneOver (K : StratifiedComplex L (c + 1)) (a : ℕ) (ℓ : Σ i, L i)
    (hℓ : c ≤ ℓ.1) : IsConeAt (coneOver K a ℓ hℓ) a := by
  have h : ∀ s : Finset ℕ, (insert a s).erase a = s.erase a := fun s => by
    ext v
    simp only [mem_erase, mem_insert]
    tauto
  have hne : ∀ s ∈ (coneOver K a ℓ hℓ).faces, s ≠ {a} → insert a s ≠ {a} := fun s hs hs' he =>
    hs' ((subset_singleton_iff.1 ((subset_insert a s).trans he.subset)).resolve_left
      (nonempty_of_mem_faces hs).ne_empty)
  refine ⟨mem_faces_coneOver.2 (Or.inl rfl), fun s hs => ?_, fun s hs hs' => ?_⟩
  · rw [mem_faces_coneOver] at hs ⊢
    exact hs.imp (fun h => by rw [h, insert_eq_of_mem (mem_singleton_self a)])
      fun h' => (h s).symm ▸ h'
  · rw [label_coneOver, label_coneOver, if_neg (hne s hs hs'), if_neg hs', h]

/-- The link of the apex is the base. -/
theorem link_coneOver (ha : a ∉ K.vertices) (ℓ : Σ i, L i) (hℓ : c ≤ ℓ.1) :
    (coneOver K a ℓ hℓ).link a = K := by
  have hlab : ∀ s, ((coneOver K a ℓ hℓ).link a).label s = K.label s := fun s => by
    show (if a ∈ s ∨ s = ∅ then none else coneLabel K a ℓ (insert a s)) = _
    split_ifs with h
    · refine (Option.not_isSome_iff_eq_none.1 fun hs => ?_).symm
      rcases h with h | h
      · exact ha (mem_vertices_of_mem hs h)
      · exact (nonempty_of_mem_faces hs).ne_empty h
    · obtain ⟨has, hne⟩ := not_or.1 h
      rw [coneLabel, if_neg, erase_insert has]
      intro he
      exact hne ((erase_insert has).symm.trans (by rw [he, erase_singleton]))
  refine ext_of_isTop hlab fun s hs => ?_
  obtain ⟨has, hne, -⟩ := mem_faces_link.1 hs.mem_faces
  rw [orient_link hs, orient_coneOver ((isTop_link hs.mem_faces).1 hs) fun he =>
    hne.ne_empty ((erase_insert has).symm.trans (by rw [he, erase_singleton])),
    erase_insert has, mul_assoc, Int.units_mul_self, mul_one]

/-- An isomorphism of complexes extends to the cones on them: the weight of the apex is kept and
the point below moves by the isomorphism. -/
theorem exists_iso_coneOver {K' : StratifiedComplex L (c + 1)} {a' : ℕ} (e : Iso K K')
    (ha : a ∉ K.vertices) (ha' : a' ∉ K'.vertices) (ℓ : Σ i, L i) (hℓ : c ≤ ℓ.1) :
    ∃ E : Iso (coneOver K a ℓ hℓ) (coneOver K' a' ℓ hℓ),
      (∀ y, y.1 a = 1 → (E.toHomeomorph y).1 = Pi.single a' 1) ∧
      ∀ (y : (coneOver K a ℓ hℓ).Space) (z : K.Space), y.1 a < 1 →
        (∀ v, v ≠ a → y.1 v = (1 - y.1 a) * z.1 v) → ∀ v, (E.toHomeomorph y).1 v =
          if v = a' then y.1 a else (1 - y.1 a) * (e.toHomeomorph z).1 v := by
  have hP := isConeAt_coneOver K a ℓ hℓ
  have hQ := isConeAt_coneOver K' a' ℓ hℓ
  have hlab : (coneOver K a ℓ hℓ).label {a} = (coneOver K' a' ℓ hℓ).label {a'} :=
    (if_pos rfl).trans (if_pos rfl).symm
  have hor : (coneOver K a ℓ hℓ).orient {a} = (coneOver K' a' ℓ hℓ).orient {a'} := by
    have : ∀ (K₁ : StratifiedComplex L (c + 1)) (b : ℕ),
        (coneOver K₁ b ℓ hℓ).orient {b} = 1 := fun K₁ b => by
      simp only [coneOver, topOrient]
      split_ifs <;> rfl
    rw [this, this]
  obtain ⟨l, hl⟩ : ∃ l : Iso ((coneOver K a ℓ hℓ).link a) ((coneOver K' a' ℓ hℓ).link a'),
      ∀ (q : ((coneOver K a ℓ hℓ).link a).Space) (z : K.Space), q.1 = z.1 →
        (l.toHomeomorph q).1 = (e.toHomeomorph z).1 := by
    rw [link_coneOver ha, link_coneOver ha']
    exact ⟨e, fun q z h => by rw [show q = z from Subtype.ext h]⟩
  obtain ⟨E, hE⟩ := exists_iso_coneFun hP hQ l hlab hor
  refine ⟨E, fun y hy => ?_, fun y z hy hz v => ?_⟩
  · exact (hE y).trans (coneFun_of_not_lt hP l y (by rw [hy]; exact lt_irrefl 1))
  · rw [hE]
    split_ifs with hv
    · rw [hv, coneFun_apex]
    · rw [coneFun_of_ne hP l y hy hv, hl (hP.base y hy) z (funext fun w => ?_)]
      show (if w = a then 0 else y.1 w / (1 - y.1 a)) = z.1 w
      split_ifs with hw
      · rw [hw]
        exact (z.2.2.1 a (fun h => ha (mem_vertexFinset.1 h))).symm
      · rw [hz w hw, mul_div_cancel_left₀ _ (sub_pos.2 hy).ne']

end coneOver

end DefectTQFT.StratifiedComplex

end
