/-
The doubles at both ends of an interval on one standard form.
-/
import Canon.Lemmas.ConformalNet.Gluing
import Canon.Lemmas.VonNeumann.CentralCorner.Extension
import Canon.Lemmas.VonNeumann.StandardForm.Uniqueness

/-!
# The doubles at the two ends of an interval

On a standard form of `A(O)` the vacuum sector axioms represent the doubles `D₁`, `D₂` of pieces
at the two ends of `O`. Glued with the left action of `O` they make a representation of one
interval containing both, so by the split property they extend to `A(D₁) ⊗̄ A(D₂)`.

## Main results

* `ConformalNet.Net.ExtendsToDouble.exists_on`: every standard form serves for a double.
* `ConformalNet.Net.IsConformal.exists_rep_hull`: the representation of an interval with both
  doubles.
* `ConformalNet.Net.IsConformal.exists_rep_ends`: the representation of `A(D₁) ⊗̄ A(D₂)`.
-/

open Set VonNeumannAlgebra

noncomputable section

namespace ConformalNet.Net

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar instHomCoe instElementsCoe instElementsRepCoe

variable {A : Net}

/-- An extension to a double exists on every standard form. -/
theorem ExtendsToDouble.exists_on {J D : Interval} {M : VonNeumannAlgCat.{0}}
    {j : (A.alg J).Elements → M.Elements} {σ τ : Interval.Emb J D}
    (h : A.ExtendsToDouble M j σ τ) (S : StandardForm M.alg) :
    ∃ Φ : (A.alg D).Elements →⋆ₐ[ℂ] (S.space →L[ℂ] S.space), IsNormalMap (fun z => Φ z) ∧
      (∀ x, Φ (A.map σ x) = S.rep (j x)) ∧ ∀ x, Φ (A.map τ x) = (S.right (j x)).unop := by
  obtain ⟨S', Φ, hΦ, hσ, hτ⟩ := h
  obtain ⟨U, hU, -, hUR, -⟩ := S'.exists_unitary S
  let c : NormalStarAlgHom (A.alg D).alg (allOperators S'.space) :=
    .ofRep Φ hΦ fun _ => mem_allOperators _
  refine ⟨(conjRep (allOperators S'.space) U).comp c.toStarAlgHom,
    (isNormalMap_conjRep _ U).comp c, fun x => ?_, fun x => ?_⟩
  · refine ContinuousLinearMap.ext fun v => ?_
    show U (Φ (A.map σ x) (U.symm v)) = _
    rw [hσ, hU, U.apply_symm_apply]
  · refine ContinuousLinearMap.ext fun v => ?_
    show U (Φ (A.map τ x) (U.symm v)) = _
    rw [hτ, hUR, U.apply_symm_apply]

section Ends

variable (hA : A.IsConformal) {O : Interval} {m n' : ℝ} (hm : O.lo < m) (hmO : m < O.hi)
  (hn'O : n' < O.hi) (hOn' : O.lo < n') (S : StandardForm (A.alg O).alg)
  (Φ₁ : (A.alg (O.initial hm).doubleLo).Elements →⋆ₐ[ℂ] (S.space →L[ℂ] S.space))
  (hΦ₁ : IsNormalMap fun z => Φ₁ z)
  (hσ₁ : ∀ x, Φ₁ (A.map (Interval.Emb.incl (I := O.initial hm) (J := (O.initial hm).doubleLo)
      (by simp only [Interval.doubleLo, Interval.initial]; linarith) (le_refl m)) x) =
    S.rep (A.map (Interval.Emb.incl (I := O.initial hm) (J := O) (le_refl O.lo) hmO.le) x))
  (hτ₁ : ∀ x, Φ₁ (A.map (O.initial hm).reflectLo x) =
    (S.right (A.map (Interval.Emb.incl (I := O.initial hm) (J := O) (le_refl O.lo) hmO.le) x)).unop)
  (Φ₂ : (A.alg (O.final hn'O).doubleHi).Elements →⋆ₐ[ℂ] (S.space →L[ℂ] S.space))
  (hΦ₂ : IsNormalMap fun z => Φ₂ z)
  (hσ₂ : ∀ x, Φ₂ (A.map (Interval.Emb.incl (I := O.final hn'O) (J := (O.final hn'O).doubleHi)
      (le_refl n') (by simp only [Interval.doubleHi, Interval.final]; linarith)) x) =
    S.rep (A.map (Interval.Emb.incl (I := O.final hn'O) (J := O) hOn'.le (le_refl O.hi)) x))
  (hτ₂ : ∀ x, Φ₂ (A.map (O.final hn'O).reflectHi x) =
    (S.right (A.map (Interval.Emb.incl (I := O.final hn'O) (J := O) hOn'.le (le_refl O.hi))
      x)).unop)
  (hmn' : m < n')

include hA hΦ₁ hσ₁ hτ₁ hΦ₂ hσ₂ hτ₂ hmn'

/-- The doubles of disjoint pieces at the two ends commute. -/
theorem IsConformal.commute_doubles (x : (A.alg (O.initial hm).doubleLo).Elements)
    (y : (A.alg (O.final hn'O).doubleHi).Elements) : Commute (Φ₂ y) (Φ₁ x) := by
  have hedge := fun w u => hA.commute_double_initial hOn' hn'O S Φ₂ hΦ₂ hσ₂ hτ₂ w u
  have hc : ∀ z, A.map (Interval.Emb.incl (I := O.initial hm) (J := O) (le_refl O.lo) hmO.le) z =
      A.map (Interval.Emb.incl (I := O.initial hOn') (J := O) (le_refl O.lo) hn'O.le)
        (A.map (Interval.Emb.incl (I := O.initial hm) (J := O.initial hOn') (le_refl O.lo) hmn'.le)
          z) := fun z => by
    rw [← A.map_comp]; rfl
  refine hA.commute_of_pieces (Interval.Emb.incl (I := O.initial hm)
      (J := (O.initial hm).doubleLo) (by simp only [Interval.doubleLo, Interval.initial]; linarith)
      (le_refl m)) (O.initial hm).reflectLo ?_ Φ₁ hΦ₁ (T := Set.range Φ₂) ?_ ?_ ?_ x _ ⟨y, rfl⟩
  · ext t
    simp only [Interval.Emb.range, Set.mem_union, Set.mem_range, Interval.Emb.incl,
      Interval.reflectLo, Subtype.exists, Interval.carrier, Interval.initial, mem_Icc,
      Interval.doubleLo]
    constructor
    · rintro (⟨a, ⟨h, h'⟩, rfl⟩ | ⟨a, ⟨h, h'⟩, rfl⟩) <;>
        exact ⟨by linarith only [h, h', hm], by linarith only [h, h', hm]⟩
    · rintro ⟨h, h'⟩
      rcases le_total O.lo t with ht | ht
      · exact .inl ⟨t, ⟨ht, h'⟩, rfl⟩
      · exact .inr ⟨2 * O.lo - t, ⟨by linarith only [ht], by linarith only [h]⟩, by ring⟩
  · rintro _ ⟨u, rfl⟩
    exact ⟨star u, StarHomClass.map_star _ _⟩
  · rintro z _ ⟨v, rfl⟩
    rw [hσ₁, hc]
    exact (hedge _ v).1.symm
  · rintro z _ ⟨v, rfl⟩
    rw [hτ₁, hc]
    exact (hedge _ v).2.symm

/-- The two doubles and the left action glue to a representation of one interval. -/
theorem IsConformal.exists_glue_ends {n : ℝ} (hn'n : n' < n) (hn : n < O.hi) {K : Interval}
    (hKlo : K.lo = 2 * O.lo - m) (hKhi : K.hi = 2 * O.hi - n) :
    ∃ π : (A.alg K).Elements →⋆ₐ[ℂ] (S.space →L[ℂ] S.space), IsNormalMap (fun z => π z) ∧
      (∀ (k : Interval.Emb (O.initial hm).doubleLo K),
        (∀ t, (k t : ℝ) = t) → ∀ z, π (A.map k z) = Φ₁ z) ∧
      ∀ (J : Interval) (k : Interval.Emb J K) (k' : Interval.Emb J (O.final hn'O).doubleHi),
        (∀ t, (k t : ℝ) = t) → (∀ t, (k' t : ℝ) = t) →
          ∀ z, π (A.map k z) = Φ₂ (A.map k' z) := by
  have he := exists_between (α := ℝ) hn'O
  obtain ⟨e, hne, heO⟩ := he
  have hright : ∀ a b, Commute (S.rep a) (S.right b).unop := fun a b =>
    S.toBimodule.left_right_comm a b
  have hlo : 2 * O.lo - m < O.lo := by linarith only [hm]
  have hlo' : 2 * O.lo - m ≤ O.lo := hlo.le
  have hloe : 2 * O.lo - m < e := by linarith only [hlo, hOn', hne]
  have hlon : 2 * O.lo - m < n' := hlo.trans hOn'
  have hme : m ≤ e := (hmn'.trans hne).le
  have hem : 2 * O.lo - (2 * O.lo - m) ≤ m := by linarith only
  have hlb : O.lo ≤ 2 * O.lo - O.lo := by linarith only
  have hen : e ≤ 2 * O.hi - n := by linarith only [heO, hn]
  have hnn : 2 * O.hi - n < 2 * O.hi - n' := by linarith only [hn'n]
  have heE : e ≤ 2 * O.hi - n' := hen.trans hnn.le
  have hOE : O.hi ≤ 2 * O.hi - n' := by linarith only [hn'O]
  -- glue the left double with `O`
  let L : Interval := ⟨2 * O.lo - m, O.lo, hlo⟩
  let K₁ : Interval := ⟨2 * O.lo - m, e, hloe⟩
  let back : Interval.Emb L (O.initial hm) := Interval.Emb.reflect (2 * O.lo) hlb hem
  obtain ⟨π₁, hπ₁, hπ₁D, hπ₁O⟩ := hA.exists_glue_right (L := L) (M := O.initial hm) (K := K₁)
    Φ₁ hΦ₁ S.rep (I₁ := (O.initial hm).doubleLo) (I₂ := O)
    hlo hm rfl hme heO rfl rfl rfl rfl
    (Interval.Emb.incl (I := L) (J := (O.initial hm).doubleLo) (le_refl (2 * O.lo - m))
      (show O.lo ≤ m from hm.le)) (fun _ => rfl)
    (Interval.Emb.incl (I := O.initial hm) (J := (O.initial hm).doubleLo) hlo' (le_refl m))
    (fun _ => rfl)
    (Interval.Emb.incl (I := O.initial hm) (J := O) (le_refl O.lo) hmO.le) (fun _ => rfl)
    hσ₁ (fun x y => by
      rw [← A.map_map_eq (O.initial hm).reflectLo back
        (Interval.Emb.incl (I := L) (J := (O.initial hm).doubleLo) (le_refl (2 * O.lo - m))
          (show O.lo ≤ m from hm.le))
        (fun t => sub_sub_cancel (2 * O.lo) (t : ℝ)), hτ₁]
      exact (hright _ _).symm)
  -- glue the result with the right double
  let L' : Interval := ⟨2 * O.lo - m, n', hlon⟩
  let M' : Interval := ⟨n', e, hne⟩
  let ι : Interval.Emb L' K₁ :=
    Interval.Emb.incl (I := L') (J := K₁) (le_refl (2 * O.lo - m)) hne.le
  have hιp : ι.IsPreserving := Interval.Emb.isPreserving_incl _ _
  let f : Interval.Emb (O.initial hm).doubleLo L' :=
    Interval.Emb.incl (I := (O.initial hm).doubleLo) (J := L') (le_refl (2 * O.lo - m)) hmn'.le
  let g : Interval.Emb (O.initial hOn') L' :=
    Interval.Emb.incl (I := O.initial hOn') (J := L') hlo' (le_refl n')
  have hcomm : ∀ x y, Commute (π₁ (A.map ι x)) (Φ₂ y) := fun x y => by
    have hedge := fun w u => hA.commute_double_initial hOn' hn'O S Φ₂ hΦ₂ hσ₂ hτ₂ w u
    refine (hA.commute_of_pieces f g ?_ (π₁.comp (A.mapHom ι hιp))
      (hπ₁.comp (A.normalMapHom ι hιp)) (T := Set.range Φ₂) ?_ ?_ ?_ x _ ⟨y, rfl⟩).symm
    · rw [range_eq_Icc_of_forall_eq f (fun _ => rfl), range_eq_Icc_of_forall_eq g (fun _ => rfl)]
      show Icc (2 * O.lo - m) m ∪ Icc O.lo n' = Icc (2 * O.lo - m) n'
      rw [Icc_union_Icc' hm.le hlon.le, min_eq_left hlo', max_eq_right hmn'.le]
    · rintro _ ⟨u, rfl⟩
      exact ⟨star u, StarHomClass.map_star _ _⟩
    · rintro z _ ⟨u, rfl⟩
      show Commute _ (π₁ (A.map ι (A.map f z)))
      rw [← A.map_comp, hπ₁D (ι.comp f) (fun _ => rfl)]
      exact hA.commute_doubles hm hmO hn'O hOn' S Φ₁ hΦ₁ hσ₁ hτ₁ Φ₂ hΦ₂ hσ₂ hτ₂ hmn' z u
    · rintro w _ ⟨u, rfl⟩
      show Commute _ (π₁ (A.map ι (A.map g w)))
      rw [← A.map_comp, hπ₁O _ (ι.comp g)
        (Interval.Emb.incl (I := O.initial hOn') (J := O) (le_refl O.lo) hn'O.le)
        (fun _ => rfl) (fun _ => rfl)]
      exact (hedge w u).1.symm
  let mO : Interval.Emb M' O := Interval.Emb.incl (I := M') (J := O) hOn'.le heO.le
  obtain ⟨π₂, hπ₂, hπ₂K, hπ₂E⟩ := hA.exists_glue_right (L := L') (M := M') (K := K)
    π₁ hπ₁ Φ₂ (I₁ := K₁) (I₂ := (O.final hn'O).doubleHi)
    hlon hne hKlo (hKhi ▸ hen) (hKhi ▸ hnn) rfl rfl rfl rfl ι (fun _ => rfl)
    (Interval.Emb.incl (I := M') (J := K₁) hlon.le (le_refl e)) (fun _ => rfl)
    (Interval.Emb.incl (I := M') (J := (O.final hn'O).doubleHi) (le_refl n') heE) (fun _ => rfl)
    (fun z => by
      rw [hπ₁O M' _ mO (fun _ => rfl) (fun _ => rfl),
        ← A.map_map_eq (Interval.Emb.incl (I := O.final hn'O)
          (J := (O.final hn'O).doubleHi) (le_refl n') hOE)
          (Interval.Emb.incl (I := M') (J := O.final hn'O) (le_refl n') heO.le)
          (Interval.Emb.incl (I := M') (J := (O.final hn'O).doubleHi) (le_refl n') heE)
          (fun _ => rfl), hσ₂, A.map_map_eq _ _ mO (fun _ => rfl)])
    hcomm
  refine ⟨π₂, hπ₂, fun k hk z => ?_, hπ₂E⟩
  let kD : Interval.Emb (O.initial hm).doubleLo K₁ := Interval.Emb.incl
    (I := (O.initial hm).doubleLo) (J := K₁) (le_refl (2 * O.lo - m)) hme
  let kK : Interval.Emb K₁ K := Interval.Emb.incl (I := K₁) hKlo.le (hKhi ▸ hen)
  rw [← A.map_map_eq kK kD k (fun t => (hk t).symm), hπ₂K kK (fun _ => rfl),
    hπ₁D kD (fun _ => rfl)]

end Ends

/-- One interval containing the doubles of `[lo, m]` and `[n, hi]`, `m < n`, is represented on a
standard form of `A(O)`, each part in `O` from the left and each mirror image from the right. -/
theorem IsConformal.exists_rep_hull (hA : A.IsConformal) {O K : Interval} {m n : ℝ}
    (hm : O.lo < m) (hmn : m < n) (hn : n < O.hi) (hKlo : K.lo = 2 * O.lo - m)
    (hKhi : K.hi = 2 * O.hi - n) (S : StandardForm (A.alg O).alg) :
    ∃ π : (A.alg K).Elements →⋆ₐ[ℂ] (S.space →L[ℂ] S.space), IsNormalMap (fun z => π z) ∧
      ∀ {J : Interval} (i : Interval.Emb J K) (j : Interval.Emb J O),
        ((∀ t, (j t : ℝ) ≤ m) →
          ((∀ t, (i t : ℝ) = j t) → ∀ x, π (A.map i x) = S.rep (A.map j x)) ∧
          ((∀ t, (i t : ℝ) = 2 * O.lo - j t) →
            ∀ x, π (A.map i x) = (S.right (A.map j x)).unop)) ∧
        ((∀ t, n ≤ (j t : ℝ)) →
          ((∀ t, (i t : ℝ) = j t) → ∀ x, π (A.map i x) = S.rep (A.map j x)) ∧
          ((∀ t, (i t : ℝ) = 2 * O.hi - j t) →
            ∀ x, π (A.map i x) = (S.right (A.map j x)).unop)) := by
  have hmO : m < O.hi := hmn.trans hn
  obtain ⟨Φ₁, hΦ₁, hσ₁, hτ₁⟩ := (hA.vacuumSectorLo O hm hmO).exists_on S
  obtain ⟨n', hmn', hn'n⟩ := exists_between (α := ℝ) hmn
  have hn'O : n' < O.hi := hn'n.trans hn
  have hOn' : O.lo < n' := hm.trans hmn'
  obtain ⟨Φ₂, hΦ₂, hσ₂, hτ₂⟩ := (hA.vacuumSectorHi O hn'O hOn').exists_on S
  obtain ⟨π, hπ, hπ₁, hπ₂⟩ := hA.exists_glue_ends hm hmO hn'O hOn' S Φ₁ hΦ₁ hσ₁ hτ₁ Φ₂ hΦ₂ hσ₂
    hτ₂ hmn' hn'n hn hKlo hKhi
  have hL₁ : 2 * O.lo - m ≤ O.lo := by linarith only [hm]
  have hOE : O.hi ≤ 2 * O.hi - n' := by linarith only [hn'O]
  have hmK : m ≤ K.hi := by linarith only [hmn, hn, hKhi]
  let f : Interval.Emb (O.initial hm).doubleLo K := Interval.Emb.incl hKlo.le hmK
  refine ⟨π, hπ, fun {J} i j => ⟨fun hj => ?_, fun hj => ?_⟩⟩
  · have hr : j.range ⊆ (O.initial hm).carrier := by
      rintro _ ⟨t, rfl⟩
      exact ⟨(j t).2.1, hj t⟩
    refine ⟨fun h x => ?_, fun h x => ?_⟩
    · rw [← A.map_map_eq f ((Interval.Emb.incl (I := O.initial hm)
          (J := (O.initial hm).doubleLo) hL₁ (le_refl m)).comp (j.corestrict _ hr)) i
          (fun t => (h t).symm), hπ₁ f (fun _ => rfl), A.map_comp, hσ₁,
        A.map_map_eq _ (j.corestrict _ hr) j (fun _ => rfl)]
    · rw [← A.map_map_eq f ((O.initial hm).reflectLo.comp (j.corestrict _ hr)) i
          (fun t => (h t).symm), hπ₁ f (fun _ => rfl), A.map_comp, hτ₁,
        A.map_map_eq _ (j.corestrict _ hr) j (fun _ => rfl)]
  · have hr : j.range ⊆ (O.final hn'O).carrier := by
      rintro _ ⟨t, rfl⟩
      exact ⟨hn'n.le.trans (hj t), (j t).2.2⟩
    have key : ∀ (e : Interval.Emb J (O.final hn'O).doubleHi), (∀ t, (i t : ℝ) = e t) →
        ∀ x, π (A.map i x) = Φ₂ (A.map e x) := fun e he x => by
      obtain ⟨c, d, hc, hcd, hd, hr'⟩ := i.range_eq_Icc
      have hlo : (O.final hn'O).doubleHi.lo ≤ c := by
        obtain ⟨t, ht⟩ := hr'.ge (left_mem_Icc.2 hcd.le)
        refine le_of_le_of_eq ((e t).2.1.trans (he t).ge) ht
      have hhi : d ≤ (O.final hn'O).doubleHi.hi := by
        obtain ⟨t, ht⟩ := hr'.ge (right_mem_Icc.2 hcd.le)
        refine le_of_eq_of_le ht.symm ((he t).le.trans (e t).2.2)
      let L : Interval := ⟨c, d, hcd⟩
      rw [← A.map_map_eq (Interval.Emb.incl (I := L) (J := K) hc hd) (i.corestrict L hr'.le) i
          (fun _ => rfl),
        hπ₂ L (Interval.Emb.incl (I := L) (J := K) hc hd)
          (Interval.Emb.incl (I := L) (J := (O.final hn'O).doubleHi) hlo hhi)
          (fun _ => rfl) (fun _ => rfl),
        A.map_map_eq _ (i.corestrict L hr'.le) e he]
    refine ⟨fun h x => ?_, fun h x => ?_⟩
    · rw [key ((Interval.Emb.incl (I := O.final hn'O) (J := (O.final hn'O).doubleHi)
          (le_refl n') hOE).comp (j.corestrict _ hr)) h, A.map_comp, hσ₂,
        A.map_map_eq _ (j.corestrict _ hr) j (fun _ => rfl)]
    · rw [key ((O.final hn'O).reflectHi.comp (j.corestrict _ hr)) h, A.map_comp, hτ₂,
        A.map_map_eq _ (j.corestrict _ hr) j (fun _ => rfl)]

/-- **Both ends on one standard form.**  The algebras of the doubles of `[lo, m]` and `[n, hi]`,
`m < n`, act together on a standard form of `A(O)`, each part in `O` from the left and each mirror
image from the right. -/
theorem IsConformal.exists_rep_ends (hA : A.IsConformal) {O D₁ D₂ : Interval} {m n : ℝ}
    (hm : O.lo < m) (hmn : m < n) (hn : n < O.hi) (h₁lo : D₁.lo = 2 * O.lo - m)
    (h₁hi : D₁.hi = m) (h₂lo : D₂.lo = n) (h₂hi : D₂.hi = 2 * O.hi - n)
    (S : StandardForm (A.alg O).alg) :
    ∃ Φ : (spatialTensor (A.alg D₁).alg (A.alg D₂).alg).toStarSubalgebra →⋆ₐ[ℂ]
        (S.space →L[ℂ] S.space), IsNormalMap (fun z => Φ z) ∧
      (∀ {J : Interval} (i : Interval.Emb J D₁) (j : Interval.Emb J O), (∀ t, (j t : ℝ) ≤ m) →
        ((∀ t, (i t : ℝ) = j t) → ∀ x, Φ (leftFactor _ (A.map i x)) = S.rep (A.map j x)) ∧
        ((∀ t, (i t : ℝ) = 2 * O.lo - j t) →
          ∀ x, Φ (leftFactor _ (A.map i x)) = (S.right (A.map j x)).unop)) ∧
      (∀ {J : Interval} (i : Interval.Emb J D₂) (j : Interval.Emb J O), (∀ t, n ≤ (j t : ℝ)) →
        ((∀ t, (i t : ℝ) = j t) → ∀ x, Φ (rightFactor _ (A.map i x)) = S.rep (A.map j x)) ∧
        ((∀ t, (i t : ℝ) = 2 * O.hi - j t) →
          ∀ x, Φ (rightFactor _ (A.map i x)) = (S.right (A.map j x)).unop)) := by
  have hlon : 2 * O.lo - m < 2 * O.hi - n := by linarith only [hm, hmn, hn]
  have hmK : m ≤ 2 * O.hi - n := by linarith only [hmn, hn]
  have hgK : 2 * O.lo - m ≤ D₂.lo := by linarith only [hm, hmn, h₂lo]
  let K : Interval := ⟨2 * O.lo - m, 2 * O.hi - n, hlon⟩
  obtain ⟨π, hπ, h⟩ := hA.exists_rep_hull (K := K) hm hmn hn rfl rfl S
  let f : Interval.Emb D₁ K := Interval.Emb.incl h₁lo.ge (h₁hi.le.trans hmK)
  let g : Interval.Emb D₂ K := Interval.Emb.incl hgK h₂hi.le
  obtain ⟨Φs, hΦl, hΦr⟩ := hA.split f g (Interval.Emb.isPreserving_incl _ _)
    (Interval.Emb.isPreserving_incl _ _) (by
      rw [range_eq_Icc_of_forall_eq f (fun _ => rfl), range_eq_Icc_of_forall_eq g (fun _ => rfl)]
      exact Set.disjoint_left.2 fun t h h' =>
        absurd (h₂lo ▸ h'.1) (not_le.2 (lt_of_le_of_lt (h₁hi ▸ h.2) hmn)))
  refine ⟨π.comp Φs.toStarAlgHom, hπ.comp Φs,
    fun {J} i j hj => ⟨fun e x => ?_, fun e x => ?_⟩,
    fun {J} i j hj => ⟨fun e x => ?_, fun e x => ?_⟩⟩
  · exact ((congrArg π (hΦl _)).trans (congrArg π (A.map_comp f i x).symm)).trans
      (((h (f.comp i) j).1 hj).1 e x)
  · exact ((congrArg π (hΦl _)).trans (congrArg π (A.map_comp f i x).symm)).trans
      (((h (f.comp i) j).1 hj).2 e x)
  · exact ((congrArg π (hΦr _)).trans (congrArg π (A.map_comp g i x).symm)).trans
      (((h (g.comp i) j).2 hj).1 e x)
  · exact ((congrArg π (hΦr _)).trans (congrArg π (A.map_comp g i x).symm)).trans
      (((h (g.comp i) j).2 hj).2 e x)

end ConformalNet.Net
