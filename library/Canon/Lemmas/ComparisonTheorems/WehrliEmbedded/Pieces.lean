/-
Dotted cobordisms given piece by piece.
-/
import Canon.Lemmas.ComparisonTheorems.WehrliEmbedded.DiscBasisFunctions

/-!
# Dotted cobordisms given piece by piece

A compact surface with dots between two smoothings consists of finitely many connected pieces.
Listing them by a finite type `I`, with the genus and the number of dots of each and with the
piece that each port lies on, gives `Pieces O O' I`; forgetting the names of the pieces gives a
dotted cobordism, `Pieces.record`.  This file proves the sphere, the dot and the neck-cutting
relation in this form, in which a surface may be changed at any place, for every function of dotted
cobordisms that respects them at the bottom.

## Main results

* `ComparisonTheorems.WehrliEmbedded.Pieces.apply_record_eq_zero`: a sphere without dots kills.
* `ComparisonTheorems.WehrliEmbedded.Pieces.apply_record_eq`: a sphere with one dot may be removed.
* `ComparisonTheorems.WehrliEmbedded.Pieces.apply_record_eq_add`: a tube between any two pieces, or from a
  piece to itself, may be cut.
-/

open BarNatan

noncomputable section

namespace ComparisonTheorems.WehrliEmbedded

variable {k : ℕ} {O O' : Smoothing k} {I J M : Type*} [AddCommGroup M]
  {f : DottedCobordism O O' → M}

/-- The connected pieces, named by `I`, of a surface with dots between two smoothings. -/
structure Pieces (O O' : Smoothing k) (I : Type*) where
  /-- The piece that a port lies on. -/
  piece : Port O O' → I
  piece_pair : ∀ i, piece (Sum.inl i) = piece (Sum.inl (O.pair i))
  piece_pair' : ∀ i, piece (Sum.inl i) = piece (Sum.inl (O'.pair i))
  /-- The genus of a piece. -/
  genus : I → ℕ
  /-- The number of dots on a piece. -/
  dots : I → ℕ

namespace Pieces

open Classical in
/-- The dotted cobordism made of given pieces. -/
def record [Fintype I] (P : Pieces O O' I) : DottedCobordism O O' where
  rel := Setoid.ker P.piece
  decRel := fun _ _ => Classical.dec _
  rel_pair := P.piece_pair
  rel_pair' := P.piece_pair'
  genus := fun x => P.genus (P.piece x)
  genus_congr := fun _ _ h => congrArg P.genus h
  dots := fun x => P.dots (P.piece x)
  dots_congr := fun _ _ h => congrArg P.dots h
  closed := ∑ i with i ∉ Set.range P.piece, {(P.genus i, P.dots i)}

/-- The closed components of the record are the pieces without ports. -/
theorem closed_record [Fintype I] (P : Pieces O O' I) [DecidablePred (· ∉ Set.range P.piece)] :
    P.record.closed = ∑ i with i ∉ Set.range P.piece, {(P.genus i, P.dots i)} :=
  Finset.sum_congr (Finset.filter_congr_decidable _ _ _) fun _ _ => rfl

/-- A sphere without dots makes a surface zero. -/
theorem apply_record_eq_zero [Fintype I] (P : Pieces O O' I) (hf : IsLocal f) {i : I}
    (hi : i ∉ Set.range P.piece) (hg : P.genus i = 0) (hd : P.dots i = 0) : f P.record = 0 := by
  classical
  refine hf.sphere _ ?_
  rw [closed_record, Multiset.mem_sum]
  exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩, by rw [hg, hd, Multiset.mem_singleton]⟩

/-- A sphere with one dot may be removed from a surface. -/
theorem apply_record_eq [Fintype I] [Fintype J] (P : Pieces O O' I) (Q : Pieces O O' J)
    (hf : IsLocal f) (e : Option J ≃ I) (hpiece : ∀ x, P.piece x = e (some (Q.piece x)))
    (hgenus : ∀ j, P.genus (e (some j)) = Q.genus j) (hdots : ∀ j, P.dots (e (some j)) = Q.dots j)
    (hg : P.genus (e none) = 0) (hd : P.dots (e none) = 1) : f P.record = f Q.record := by
  classical
  rw [← hf.dot Q.record]
  congr 1
  refine DottedCobordism.ext' (fun x y => ?_) (fun x => ?_) (fun x => ?_) ?_
  · change P.piece x = P.piece y ↔ Q.piece x = Q.piece y
    rw [hpiece, hpiece, e.apply_eq_iff_eq, Option.some.injEq]
  · change P.genus _ = Q.genus _
    rw [hpiece, hgenus]
  · change P.dots _ = Q.dots _
    rw [hpiece, hdots]
  · change P.record.closed = (0, 1) ::ₘ Q.record.closed
    rw [closed_record, closed_record, ← Multiset.singleton_add, Finset.sum_filter,
      Finset.sum_filter, ← Equiv.sum_comp e, Fintype.sum_option, if_pos, hg, hd]
    · congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hgenus, hdots]
      refine if_congr (not_congr ?_) rfl rfl
      simp only [Set.mem_range, hpiece, e.apply_eq_iff_eq, Option.some.injEq]
    · rintro ⟨x, hx⟩
      rw [hpiece, e.apply_eq_iff_eq] at hx
      exact Option.some_ne_none _ hx

open Classical in
/-- The ports on a piece. -/
def ports (P : Pieces O O' I) (i : I) : Finset (Port O O') :=
  Finset.univ.filter fun x => P.piece x = i

/-- A port lies on a piece exactly when the piece is the one through it. -/
theorem mem_ports (P : Pieces O O' I) {i : I} {x : Port O O'} :
    x ∈ P.ports i ↔ P.piece x = i := by
  classical
  exact Finset.mem_filter.trans (and_iff_right (Finset.mem_univ x))

/-- The component of the record through a port consists of the ports on one piece. -/
theorem cls_record [Fintype I] (P : Pieces O O' I) (x : Port O O') :
    P.record.toCobordism.cls x = P.ports (P.piece x) := by
  ext y
  rw [Cobordism.mem_cls, mem_ports]
  exact eq_comm

/-- A sum over the components of the record through the ports in `S` is a sum over the pieces
through them. -/
theorem sum_image_cls [Fintype I] [DecidableEq I] {M : Type*} [AddCommMonoid M]
    (P : Pieces O O' I) (S : Finset (Port O O')) (F : Finset (Port O O') → M) :
    ∑ K ∈ S.image P.record.toCobordism.cls, F K = ∑ i ∈ S.image P.piece, F (P.ports i) := by
  have h : S.image P.record.toCobordism.cls = (S.image P.piece).image P.ports := by
    rw [Finset.image_image]
    exact Finset.image_congr fun x _ => P.cls_record x
  rw [h, Finset.sum_image]
  intro i hi j _ hij
  obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hi
  exact P.mem_ports.1 (hij ▸ P.mem_ports.2 rfl)

/-- The same surface with `n` disks removed, the disk `j` from the piece `c j`: `n` further loops
appear in the bottom. -/
def puncture {n : ℕ} (P : Pieces O O' I) (c : Fin n → I) : Pieces (O.addLoops n) O' I where
  piece := Cobordism.portExt P.piece c
  piece_pair := P.piece_pair
  piece_pair' := P.piece_pair'
  genus := P.genus
  dots := P.dots

open Classical in
/-- The same surface with further dots, `d j` of them on the piece `c j`. -/
def addDots {n : ℕ} (P : Pieces O O' I) (c : Fin n → I) (d : Fin n → ℕ) : Pieces O O' I :=
  { P with dots := fun i => P.dots i + ∑ j with c j = i, d j }

/-- Filling the holes of a punctured surface by disks with dots puts these dots on the pieces. -/
theorem capOff_record_puncture [Fintype I] {n : ℕ} (P : Pieces O O' I) (c : Fin n → I)
    (d : Fin n → ℕ) : (P.puncture c).record.capOff d = (P.addDots c d).record := by
  classical
  have hold : ∀ x : Port O O', (P.puncture c).piece (Cobordism.oldPort n x) = P.piece x :=
    Cobordism.portExt_oldPort P.piece c
  have hnew : ∀ j, (P.puncture c).piece (Cobordism.newPort O O' j) = c j := fun _ => rfl
  have hsum : ∀ i, ∑ j with Cobordism.newPort O O' j ∈ (P.puncture c).ports i, d j =
      ∑ j with c j = i, d j := fun i => Finset.sum_congr (Finset.filter_congr fun j _ => by
        rw [mem_ports, hnew]) fun _ _ => rfl
  refine DottedCobordism.ext' (fun x y => ?_) (fun x => ?_) (fun x => ?_) ?_
  · change (P.puncture c).piece _ = (P.puncture c).piece _ ↔ P.piece x = P.piece y
    rw [hold, hold]
  · change P.genus ((P.puncture c).piece _) = P.genus (P.piece x)
    rw [hold]
  · change P.dots ((P.puncture c).piece _) + ∑ j with Cobordism.newPort O O' j ∈
      (P.puncture c).record.toCobordism.cls _, d j = P.dots (P.piece x) + _
    rw [cls_record, hold]
    congr 1
    exact hsum _
  · change (P.puncture c).record.closed + Multiset.map _ _ = _
    rw [closed_record, closed_record, Finset.map_val_eq_sum_singleton, Finset.filter_image,
      sum_image_cls]
    have h1 : ∑ i with i ∉ Set.range (P.puncture c).piece,
        ({((P.puncture c).genus i, (P.puncture c).dots i)} : Multiset (ℕ × ℕ)) =
        ∑ i with i ∉ Set.range (P.puncture c).piece,
          {(P.genus i, P.dots i + ∑ j with c j = i, d j)} := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.filter_eq_empty_iff.2, Finset.sum_empty]
      · rfl
      · exact fun j _ hj => (Finset.mem_filter.1 hi).2 ⟨Cobordism.newPort O O' j, hj⟩
    rw [h1, ← Finset.sum_filter_add_sum_filter_not
      (Finset.univ.filter fun i => i ∉ Set.range (P.addDots c d).piece)
      fun i => i ∉ Set.range (P.puncture c).piece, Finset.filter_filter, Finset.filter_filter]
    congr 1
    · refine Finset.sum_congr (Finset.filter_congr fun i _ => ?_) fun _ _ => rfl
      refine ⟨fun hi => ⟨?_, hi⟩, fun hi => hi.2⟩
      rintro ⟨x, rfl⟩
      exact hi ⟨Cobordism.oldPort n x, hold x⟩
    · refine Finset.sum_congr (Finset.ext fun i => ?_) fun i hi => ?_
      · simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, cls_record,
          mem_ports, hold, not_not, Set.mem_range]
        constructor
        · rintro ⟨p, hp, rfl⟩
          exact ⟨fun ⟨x, hx⟩ => hp x hx, p, rfl⟩
        · rintro ⟨hi, p, rfl⟩
          exact ⟨p, fun x hx => hi ⟨x, hx⟩, rfl⟩
      · obtain ⟨x, rfl⟩ := not_not.1 (Finset.mem_filter.1 hi).2.2
        rw [hsum, ← cls_record, DottedCobordism.sup_dots_cls]
        exact congrArg (fun g : ℕ => ({(g, _)} : Multiset (ℕ × ℕ)))
          ((P.puncture c).record.toCobordism.sup_genus_cls x)

/-- Joining two holes of a surface by a tube, one in the piece `a` and one in the piece `b`, makes
one piece of these two, or adds a handle to the piece when they are equal. -/
theorem neckOff_record_puncture [Fintype I] [Fintype J] (P : Pieces O O' I)
    (Q : Pieces O O' J) {a b : I} {q : I → J} (hq : Function.Surjective q)
    (hab : ∀ i i', q i = q i' ↔ i = i' ∨ (i = a ∨ i = b) ∧ (i' = a ∨ i' = b))
    (hpiece : ∀ x, Q.piece x = q (P.piece x))
    (hgenus : ∀ i, i ≠ a → i ≠ b → Q.genus (q i) = P.genus i)
    (hdots : ∀ i, i ≠ a → i ≠ b → Q.dots (q i) = P.dots i)
    (heq : a = b → Q.genus (q a) = P.genus a + 1 ∧ Q.dots (q a) = P.dots a)
    (hne : a ≠ b → Q.genus (q a) = P.genus a + P.genus b ∧ Q.dots (q a) = P.dots a + P.dots b) :
    (P.puncture ![a, b]).record.neckOff = Q.record := by
  classical
  have hold : ∀ x : Port O O', (P.puncture ![a, b]).piece (Cobordism.oldPort 2 x) = P.piece x :=
    Cobordism.portExt_oldPort P.piece _
  have hneck : ∀ x : Port O O', (P.puncture ![a, b]).record.toCobordism.OnNeck
      (Cobordism.oldPort 2 x) ↔ P.piece x = a ∨ P.piece x = b := by
    intro x
    change a = (P.puncture ![a, b]).piece _ ∨ b = (P.puncture ![a, b]).piece _ ↔ _
    rw [hold, eq_comm, @eq_comm _ b]
  have hqa : ∀ i, i = a ∨ i = b → q i = q a := fun i hi => (hab i a).2 (Or.inr ⟨hi, Or.inl rfl⟩)
  have hng : (P.puncture ![a, b]).record.toCobordism.neckGenus = Q.genus (q a) := by
    change P.genus a + (if a = b then 1 else P.genus b) = _
    split_ifs with h
    exacts [(heq h).1.symm, (hne h).1.symm]
  have hnd : (P.puncture ![a, b]).record.neckDots = Q.dots (q a) := by
    change P.dots a + (if a = b then 0 else P.dots b) = _
    split_ifs with h
    exacts [(heq h).2.symm, (hne h).2.symm]
  refine DottedCobordism.ext' (fun x y => ?_) (fun x => ?_) (fun x => ?_) ?_
  · change (P.puncture ![a, b]).piece _ = (P.puncture ![a, b]).piece _ ∨ _ ∧ _ ↔
      Q.piece x = Q.piece y
    rw [hneck, hneck, hold, hold, hpiece, hpiece, hab]
  · change (if _ then _ else P.genus ((P.puncture ![a, b]).piece _)) = Q.genus (Q.piece x)
    rw [hng, hold, hpiece]
    split_ifs with h
    · rw [hqa _ ((hneck x).1 h)]
    · rw [hneck, not_or] at h
      exact (hgenus _ h.1 h.2).symm
  · change (if _ then _ else P.dots ((P.puncture ![a, b]).piece _)) = Q.dots (Q.piece x)
    rw [hnd, hold, hpiece]
    split_ifs with h
    · rw [hqa _ ((hneck x).1 h)]
    · rw [hneck, not_or] at h
      exact (hdots _ h.1 h.2).symm
  · have hclosed : (P.puncture ![a, b]).record.neckOff.closed =
        (P.puncture ![a, b]).record.closed + if ∀ x : Port O O', P.piece x ≠ a ∧ P.piece x ≠ b then
          {(Q.genus (q a), Q.dots (q a))} else 0 := by
      refine congrArg (_ + ·) (if_congr (forall_congr' fun x => ?_) ?_ rfl)
      · rw [hneck, not_or]
      · rw [hng, hnd]
    rw [hclosed, closed_record, closed_record]
    have hrange : ∀ i, i ∉ Set.range (P.puncture ![a, b]).piece ↔
        (i ≠ a ∧ i ≠ b) ∧ ∀ x, P.piece x ≠ i := by
      intro i
      refine ⟨fun hi => ⟨⟨?_, ?_⟩, fun x hx => hi ⟨_, (hold x).trans hx⟩⟩, ?_⟩
      · rintro rfl
        exact hi ⟨Cobordism.newPort O O' 0, rfl⟩
      · rintro rfl
        exact hi ⟨Cobordism.newPort O O' 1, rfl⟩
      · rintro ⟨⟨hia, hib⟩, hi⟩ ⟨p, rfl⟩
        rcases Cobordism.exists_oldPort_or_newPort p with ⟨x, rfl⟩ | ⟨j, rfl⟩
        · exact hi x (hold x).symm
        · fin_cases j
          · exact hia rfl
          · exact hib rfl
    rw [Finset.sum_filter (fun j => j ∉ Set.range Q.piece),
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (q a)), add_comm]
    congr 1
    · refine if_congr ⟨?_, ?_⟩ rfl rfl
      · rintro h ⟨x, hx⟩
        rw [hpiece, hab] at hx
        rcases hx with hx | ⟨hx | hx, -⟩
        · exact (h x).1 hx
        · exact (h x).1 hx
        · exact (h x).2 hx
      · intro h x
        refine ⟨fun hx => h ⟨x, ?_⟩, fun hx => h ⟨x, ?_⟩⟩
        · rw [hpiece, hx]
        · rw [hpiece, hx, hqa b (Or.inr rfl)]
    · rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun i _ => q i) (fun i hi => ?_) (fun i hi i' hi' h => ?_)
        (fun j hj => ?_) fun i hi => ?_
      · obtain ⟨⟨hia, hib⟩, hi⟩ := (hrange i).1 (Finset.mem_filter.1 hi).2
        refine Finset.mem_filter.2 ⟨Finset.mem_erase.2 ⟨fun h => ?_, Finset.mem_univ _⟩, ?_⟩
        · rcases (hab i a).1 h with h | ⟨h | h, -⟩
          exacts [hia h, hia h, hib h]
        · rintro ⟨x, hx⟩
          rw [hpiece, hab] at hx
          rcases hx with hx | ⟨-, hx | hx⟩
          exacts [hi x hx, hia hx, hib hx]
      · obtain ⟨⟨hia, hib⟩, -⟩ := (hrange i).1 (Finset.mem_filter.1 hi).2
        rcases (hab i i').1 h with h | ⟨h | h, -⟩
        exacts [h, absurd h hia, absurd h hib]
      · obtain ⟨hj, hj'⟩ := Finset.mem_filter.1 hj
        obtain ⟨i, rfl⟩ := hq j
        refine ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, (hrange i).2 ⟨⟨?_, ?_⟩, ?_⟩⟩, rfl⟩
        · rintro rfl
          exact (Finset.mem_erase.1 hj).1 rfl
        · rintro rfl
          exact (Finset.mem_erase.1 hj).1 (hqa i (Or.inr rfl))
        · rintro x rfl
          exact hj' ⟨x, hpiece x⟩
      · obtain ⟨⟨hia, hib⟩, -⟩ := (hrange i).1 (Finset.mem_filter.1 hi).2
        rw [hgenus i hia hib, hdots i hia hib]
        rfl

open Classical in
/-- The same surface with one more dot on the piece `i`. -/
def addDot (P : Pieces O O' I) (i : I) : Pieces O O' I :=
  { P with dots := P.dots + Pi.single i 1 }

/-- **Neck cutting.**  A surface with a tube between the pieces `a` and `b`, or with a handle on
`a = b`, is the sum of the two surfaces in which the tube is replaced by two disks, one of which
carries a dot. -/
theorem apply_record_eq_add [Fintype I] [Fintype J] (P : Pieces O O' I)
    (Q : Pieces O O' J) (hf : IsLocal f) {a b : I} {q : I → J} (hq : Function.Surjective q)
    (hab : ∀ i i', q i = q i' ↔ i = i' ∨ (i = a ∨ i = b) ∧ (i' = a ∨ i' = b))
    (hpiece : ∀ x, Q.piece x = q (P.piece x))
    (hgenus : ∀ i, i ≠ a → i ≠ b → Q.genus (q i) = P.genus i)
    (hdots : ∀ i, i ≠ a → i ≠ b → Q.dots (q i) = P.dots i)
    (heq : a = b → Q.genus (q a) = P.genus a + 1 ∧ Q.dots (q a) = P.dots a)
    (hne : a ≠ b → Q.genus (q a) = P.genus a + P.genus b ∧ Q.dots (q a) = P.dots a + P.dots b) :
    f Q.record = f (P.addDot a).record + f (P.addDot b).record := by
  classical
  rw [← P.neckOff_record_puncture Q hq hab hpiece hgenus hdots heq hne, hf.neck,
    capOff_record_puncture, capOff_record_puncture]
  have h : ∀ (d : Fin 2 → ℕ) (c : I), (∀ i, (∑ j, if ![a, b] j = i then d j else 0) =
      if i = c then 1 else 0) → P.addDots ![a, b] d = P.addDot c := fun d c hd => by
    unfold addDots addDot
    congr 1
    funext i
    rw [Finset.sum_filter, Pi.add_apply, Pi.single_apply, hd]
  rw [h ![1, 0] a fun i => by simp [eq_comm], h ![0, 1] b fun i => by simp [eq_comm]]

end Pieces

end ComparisonTheorems.WehrliEmbedded
