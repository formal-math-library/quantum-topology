import Canon.Lemmas.CombinatorialMap.FaceWord

/-!
# Cutting and pasting boundary words

The operations of the classification of closed surfaces on boundary words of combinatorial maps,
obtained from the moves M1 and M2 and their inverses.

## Main results

* `CombinatorialMapB.WordJoined.pendantMerge`: two faces become one, with a pendant edge.
* `CombinatorialMapB.WordJoined.spur`: an edge with a free end is removed.
* `CombinatorialMapB.WordJoined.cutPaste`: a face is cut along a new edge and glued along an
  old one.
* `CombinatorialMapB.WordJoined.handle`: two interlaced edges are collected in a handle.
* `CombinatorialMapB.WordJoined.float`: a handle can stand at any place of the word.
-/

universe u

namespace CombinatorialMapB

variable {W : List (List Letter.{u})} {a b c d : Letter.{u}}

/-- A word with the same letters is a word. -/
theorem IsWord.of_perm {W' : List (List Letter.{u})} (hW : IsWord W)
    (h : W'.flatten.Perm W.flatten) : IsWord W' :=
  ⟨h.nodup_iff.2 hW.nodup, fun x hx => h.mem_iff.2 (hW.neg_mem x (h.mem_iff.1 hx))⟩

/-- A word with one new letter is a word. -/
theorem IsWord.of_perm_cons {W' : List (List Letter.{u})} (hW : IsWord W) (hc : c ∉ W.flatten)
    (hc' : -c ∉ W.flatten) (h : W'.flatten.Perm (c :: -c :: W.flatten)) : IsWord W' := by
  refine ⟨h.nodup_iff.2 ?_, fun x hx => h.mem_iff.2 ?_⟩
  · simp only [List.nodup_cons, List.mem_cons, not_or]
    exact ⟨⟨Letter.ne_neg c, hc⟩, hc', hW.nodup⟩
  · simp only [List.mem_cons]
    rcases List.mem_cons.1 (h.mem_iff.1 hx) with rfl | hx
    · exact Or.inr (Or.inl rfl)
    · rcases List.mem_cons.1 hx with rfl | hx
      · exact Or.inl (neg_neg c)
      · exact Or.inr (Or.inr (hW.neg_mem x hx))

namespace WordJoined

/-- The first side of a single face does not matter. -/
theorem rotate_single {l m : List Letter.{u}} (hW : IsWord [l]) (hne : l ≠ []) (h : l ~r m) :
    WordJoined [l] [m] :=
  rotate hW (by simpa using hne) h

/-- Two faces that share an edge become one face, in which that edge is pendant. -/
theorem pendantMerge {X Y : List Letter.{u}} {R : List (List Letter.{u})}
    (hW : IsWord ((X ++ [d]) :: (Y ++ [-d]) :: R)) :
    WordJoined ((X ++ [d]) :: (Y ++ [-d]) :: R) ((X ++ d :: -d :: Y) :: R) := by
  obtain ⟨p, hp, hp'⟩ := Letter.exists_fresh ((X ++ [d]) :: (Y ++ [-d]) :: R).flatten
  have hn := hW.nodup
  simp only [List.flatten_cons, List.nodup_append, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false, forall_eq] at hn hp hp'
  obtain ⟨⟨-, -, hXd⟩, ⟨⟨-, -, hYd⟩, -, hYR⟩, hXYR⟩ := hn
  have h1 : d ∉ X := fun h => hXd d h rfl
  have h2 : -d ∉ X := fun h => hXYR (-d) (Or.inl h) (-d) (Or.inl (Or.inr rfl)) rfl
  have h3 : -d ∉ Y := fun h => hYd _ h rfl
  have h4 : d ∉ Y := fun h => hXYR d (Or.inr rfl) d (Or.inl (Or.inl h)) rfl
  have h5 : R.map (List.flatMap (cutLetter d p)) = R := (List.map_congr_left fun l hl => by
    refine flatMap_cutLetter_eq_self (fun h => ?_) (fun h => ?_)
    · exact hXYR d (Or.inr rfl) d (Or.inr (List.mem_flatten.2 ⟨l, hl, h⟩)) rfl
    · exact hYR _ (Or.inr rfl) _ (List.mem_flatten.2 ⟨l, hl, h⟩) rfl).trans (List.map_id R)
  have hpd : p ≠ d := fun h => hp (Or.inl (Or.inr h))
  have e1 : WordJoined ((X ++ [d]) :: (Y ++ [-d]) :: R)
      ((X ++ [d, p]) :: (Y ++ [-p, -d]) :: R) := by
    have := subdivide hW (a := d) (p := p) (by simp) (by simpa [and_assoc] using hp)
      (by simpa [and_assoc] using hp')
    simpa [List.flatMap_append, flatMap_cutLetter_eq_self h1 h2,
      flatMap_cutLetter_eq_self h4 h3, cutLetter_self, cutLetter_neg, h5] using this
  have hne : ((X ++ [d, p]) :: (Y ++ [-p, -d]) :: R).flatten ≠ [] := by simp
  have e2 := of_perm e1.isWord_right hne (List.Perm.swap _ _ _)
  have hr : Y ++ [-p, -d] ~r -d :: Y ++ [-p] := by
    simpa using (List.isRotated_append (l := Y ++ [-p]) (l' := [-d]))
  have e3 := rotate e2.isWord_right (by simp) hr
  have e4 := of_perm e3.isWord_right (by simp) (List.Perm.swap _ _ _)
  have e5 : WordJoined ((X ++ [d, p]) :: (-d :: Y ++ [-p]) :: R)
      ((X ++ d :: -d :: Y) :: R) := by
    have hw := e4.isWord_right
    have h1' : (X ++ [d, p]) ∈ (X ++ [d, p]) :: (-d :: Y ++ [-p]) :: R := List.mem_cons_self ..
    have h2' : (-d :: (Y ++ [-p])) ∈ (X ++ [d, p]) :: (-d :: Y ++ [-p]) :: R :=
      List.mem_cons_of_mem _ (by simp)
    have hS : ∀ s ∈ [p, -d], ∃ z ∈ ((X ++ [d, p]) :: (-d :: Y ++ [-p]) :: R).flatten,
        wordStep ((X ++ [d, p]) :: (-d :: Y ++ [-p]) :: R) z = s ∧ -z ∈ [p, -d] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨⟨d, by simp, hw.wordStep_mid X [] h1', Or.inr rfl⟩,
        ⟨-p, by simp, hw.wordStep_last Y h2', Or.inl (neg_neg p)⟩⟩
    have e : X ++ [d, p] = (X ++ [d]) ++ [p] := by simp
    rw [e] at hw hS ⊢
    have := merge hw (by simp) (by simp) [p, -d] (by simp)
      (by simp [Letter.neg_ne, hpd, neg_inj]) hS
    simpa using this
  exact e1.trans (e2.trans (e3.trans (e4.trans e5)))

/-- An edge with a free end is removed from a word with one face. -/
theorem spur {Y : List Letter.{u}} (hW : IsWord [a :: -a :: Y]) (hY : Y ≠ []) :
    WordJoined [a :: -a :: Y] [Y] := by
  obtain ⟨Z, b, rfl⟩ := (List.eq_nil_or_concat' Y).resolve_left hY
  have hn := hW.nodup
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.nodup_cons,
    List.mem_cons, List.mem_append, List.nodup_append, List.not_mem_nil, or_false, forall_eq,
    not_or] at hn
  obtain ⟨⟨-, haZ, hab⟩, ⟨ha'Z, hab'⟩, -, -, hZb⟩ := hn
  have hbZ : b ∉ Z := fun h => hZb b h rfl
  have hb'Z : -b ∈ Z := by
    have := hW.neg_mem b (by simp)
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.mem_cons,
      List.mem_append, List.not_mem_nil, or_false] at this
    rcases this with h | h | h | h
    · exact absurd (neg_eq_iff_eq_neg.1 h).symm hab'
    · exact absurd (neg_injective h).symm hab
    · exact h
    · exact absurd h (Letter.neg_ne b)
  obtain ⟨Z₁, Z₂, rfl⟩ := List.append_of_mem hb'Z
  simp only [List.mem_append, List.mem_cons, not_or] at haZ ha'Z hbZ
  obtain ⟨haZ₁, hab'', haZ₂⟩ := haZ
  obtain ⟨ha'Z₁, ha'b, ha'Z₂⟩ := ha'Z
  obtain ⟨hbZ₁, -, hbZ₂⟩ := hbZ
  have hn' := hW.nodup
  have hb'Z₁ : -b ∉ Z₁ := fun h => by
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.nodup_cons,
      List.nodup_append, List.mem_cons, List.mem_append] at hn'
    exact hn'.2.2.1.2.2 _ h _ (Or.inl rfl) rfl
  have hb'Z₂ : -b ∉ Z₂ := fun h => by
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.nodup_cons,
      List.nodup_append, List.mem_cons, List.mem_append] at hn'
    exact hn'.2.2.1.2.1.1 h
  -- the edge of `b` is cut by a vertex
  have e0 : WordJoined [a :: -a :: ((Z₁ ++ -b :: Z₂) ++ [b])]
      [b :: a :: -a :: (Z₁ ++ -b :: Z₂)] := rotate_single hW (by simp)
    (by simpa using (List.isRotated_append (l := a :: -a :: (Z₁ ++ -b :: Z₂)) (l' := [b])))
  obtain ⟨p, hp, hp'⟩ := Letter.exists_fresh [b :: a :: -a :: (Z₁ ++ -b :: Z₂)].flatten
  have e1 : WordJoined [b :: a :: -a :: (Z₁ ++ -b :: Z₂)]
      [b :: p :: a :: -a :: (Z₁ ++ -p :: -b :: Z₂)] := by
    have := subdivide e0.isWord_right (a := b) (p := p) (by simp) hp hp'
    simpa [List.flatMap_append, cutLetter_self, cutLetter_neg,
      flatMap_cutLetter_eq_self hbZ₁ hb'Z₁, flatMap_cutLetter_eq_self hbZ₂ hb'Z₂,
      cutLetter_of_ne hab hab'', cutLetter_of_ne hab' ha'b] using this
  have e2 : WordJoined [b :: p :: a :: -a :: (Z₁ ++ -p :: -b :: Z₂)]
      [p :: a :: -a :: (Z₁ ++ -p :: -b :: Z₂) ++ [b]] := rotate_single e1.isWord_right (by simp)
    (by simpa using
      (List.isRotated_append (l := [b]) (l' := p :: a :: -a :: (Z₁ ++ -p :: -b :: Z₂))))
  -- an edge across the face, from the free end
  obtain ⟨c, hc, hc'⟩ :=
    Letter.exists_fresh [p :: a :: -a :: (Z₁ ++ -p :: -b :: Z₂) ++ [b]].flatten
  have hw2 : IsWord [[p, a] ++ [c], (-a :: (Z₁ ++ -p :: -b :: Z₂) ++ [b]) ++ [-c]] :=
    e2.isWord_right.of_perm_cons hc hc' (by
      simp only [List.perm_iff_count, List.flatten_cons, List.flatten_nil, List.count_append,
        List.count_cons, List.count_nil]
      intro z
      omega)
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.mem_cons, List.mem_append,
    List.not_mem_nil, or_false, not_or] at hp hp' hc hc'
  have e3 : WordJoined [[p, a] ++ [c], (-a :: (Z₁ ++ -p :: -b :: Z₂) ++ [b]) ++ [-c]]
      [p :: a :: -a :: (Z₁ ++ -p :: -b :: Z₂) ++ [b]] := by
    have := merge hw2 (by simp) (by simp) [c, -a] (by simp) (by
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
        exact ⟨Letter.neg_ne c, fun h => hc.1.2.1 (neg_injective h)⟩) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      refine ⟨⟨a, by simp, hw2.wordStep_mid [p] [] (by simp), Or.inr rfl⟩,
        ⟨-c, by simp, hw2.wordStep_last ((Z₁ ++ -p :: -b :: Z₂) ++ [b]) (by simp),
          Or.inl (neg_neg c)⟩⟩)
    simpa using this
  have hne2 : [[p, a] ++ [c], (-a :: (Z₁ ++ -p :: -b :: Z₂) ++ [b]) ++ [-c]].flatten ≠ [] := by
    simp
  have e4 := rotate hw2 hne2 (m := [a, c] ++ [p])
    (by simpa using (List.isRotated_append (l := [p]) (l' := [a, c])))
  have e5 := of_perm e4.isWord_right (by simp) (List.Perm.swap _ _ _)
  have e6 := rotate e5.isWord_right (by simp)
    (m := (-b :: Z₂ ++ b :: -c :: -a :: Z₁) ++ [-p])
    (by simpa using (List.isRotated_append (l := -a :: Z₁ ++ [-p])
      (l' := -b :: Z₂ ++ [b, -c])))
  have e7 := of_perm e6.isWord_right (by simp) (List.Perm.swap _ _ _)
  -- the new half of the edge of `b` is erased
  have e8 : WordJoined [[a, c] ++ [p], (-b :: Z₂ ++ b :: -c :: -a :: Z₁) ++ [-p]]
      [a :: c :: -b :: (Z₂ ++ b :: -c :: -a :: Z₁)] := by
    have hw := e7.isWord_right
    have := merge hw (by simp) (by simp) [p, -c, -b] (by simp) (by
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
        refine ⟨Letter.neg_ne p, fun h => ?_, fun h => ?_⟩
        · exact hc.1.1 (neg_injective h).symm
        · exact hp.1 (neg_injective h)) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      refine ⟨⟨c, by simp, hw.wordStep_mid [a] [] (by simp), Or.inr (Or.inl rfl)⟩,
        ⟨b, by simp, hw.wordStep_mid (-b :: Z₂) (-a :: Z₁ ++ [-p]) (by simp), Or.inr (Or.inr rfl)⟩,
        ⟨-p, by simp, hw.wordStep_last (Z₂ ++ b :: -c :: -a :: Z₁) (by simp),
          Or.inl (neg_neg p)⟩⟩)
    simpa using this
  -- the two vertices of valency two are erased
  have hw9 : IsWord [a :: -b :: (Z₂ ++ b :: -a :: Z₁)] := e0.isWord_right.of_perm (by
    simp only [List.perm_iff_count, List.flatten_cons, List.flatten_nil, List.count_append,
      List.count_cons, List.count_nil]
    intro z
    omega)
  have e9 : WordJoined [a :: -b :: (Z₂ ++ b :: -a :: Z₁)]
      [a :: c :: -b :: (Z₂ ++ b :: -c :: -a :: Z₁)] := by
    have := subdivide hw9 (a := a) (p := c) (by simp)
      (by simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.mem_cons,
            List.mem_append]; tauto)
      (by simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.mem_cons,
            List.mem_append]; tauto)
    simpa [List.flatMap_append, cutLetter_self, cutLetter_neg,
      flatMap_cutLetter_eq_self haZ₁ ha'Z₁, flatMap_cutLetter_eq_self haZ₂ ha'Z₂,
      cutLetter_of_ne (Ne.symm hab'') (Ne.symm ha'b),
      cutLetter_of_ne (Ne.symm hab) (Ne.symm hab')] using this
  have hw10 : IsWord [b :: (Z₁ ++ -b :: Z₂)] := by
    refine ⟨?_, fun x hx => ?_⟩
    · have := e0.isWord_right.nodup
      simp only [List.flatten_cons, List.flatten_nil, List.append_nil] at this ⊢
      exact this.sublist (by simp)
    · have h1 : x ∈ [b :: a :: -a :: (Z₁ ++ -b :: Z₂)].flatten := by
        simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.mem_cons,
          List.mem_append] at hx ⊢
        tauto
      have h2 := e0.isWord_right.neg_mem x h1
      simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.mem_cons,
        List.mem_append] at hx h2 ⊢
      rcases h2 with h | h | h | h
      · exact Or.inl h
      · rw [neg_eq_iff_eq_neg] at h
        subst h
        rcases hx with h | h | h | h
        · exact absurd h hab'
        · exact absurd h ha'Z₁
        · exact absurd h ha'b
        · exact absurd h ha'Z₂
      · obtain rfl := neg_injective h
        rcases hx with h | h | h | h
        · exact absurd h hab
        · exact absurd h haZ₁
        · exact absurd h hab''
        · exact absurd h haZ₂
      · exact Or.inr h
  have e10 : WordJoined [b :: (Z₁ ++ -b :: Z₂)] [b :: -a :: (Z₁ ++ a :: -b :: Z₂)] := by
    have := subdivide hw10 (a := b) (p := -a) (by simp)
      (by simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.mem_cons,
            List.mem_append]; tauto)
      (by simp only [neg_neg, List.flatten_cons, List.flatten_nil, List.append_nil, List.mem_cons,
            List.mem_append]; tauto)
    simpa [List.flatMap_append, cutLetter_self, cutLetter_neg,
      flatMap_cutLetter_eq_self hbZ₁ hb'Z₁, flatMap_cutLetter_eq_self hbZ₂ hb'Z₂] using this
  have e11 : WordJoined [b :: -a :: (Z₁ ++ a :: -b :: Z₂)] [a :: -b :: (Z₂ ++ b :: -a :: Z₁)] :=
    rotate_single e10.isWord_right (by simp)
      (by simpa using (List.isRotated_append (l := b :: -a :: Z₁) (l' := a :: -b :: Z₂)))
  have e12 : WordJoined [b :: (Z₁ ++ -b :: Z₂)] [(Z₁ ++ -b :: Z₂) ++ [b]] :=
    rotate_single hw10 (by simp)
      (by simpa using (List.isRotated_append (l := [b]) (l' := Z₁ ++ -b :: Z₂)))
  exact e0.trans (e1.trans (e2.trans (e3.symm.trans (e4.trans (e5.trans (e6.trans (e7.trans
    (e8.trans (e9.symm.trans (e11.symm.trans (e10.symm.trans e12)))))))))))

/-- An edge with two different faces on its two sides is erased, loop or not. -/
theorem eraseEdge {X Y : List Letter.{u}} (hW : IsWord [X ++ [d], Y ++ [-d]])
    (hne : Y ++ X ≠ []) : WordJoined [X ++ [d], Y ++ [-d]] [X ++ Y] := by
  have e1 := pendantMerge hW
  have e2 := rotate_single e1.isWord_right (by simp) (m := d :: -d :: (Y ++ X))
    (by simpa using (List.isRotated_append (l := X) (l' := d :: -d :: Y)))
  have e3 := spur e2.isWord_right hne
  exact e1.trans (e2.trans (e3.trans
    (rotate_single e3.isWord_right hne List.isRotated_append)))

/-- A face is cut along a new edge `c` and glued along the old edge `a`. -/
theorem cutPaste {A₁ A₂ B₁ B₂ : List Letter.{u}}
    (hW : IsWord [(A₁ ++ a :: A₂) ++ (B₁ ++ -a :: B₂)])
    (hc : c ∉ ((A₁ ++ a :: A₂) ++ (B₁ ++ -a :: B₂)))
    (hc' : -c ∉ ((A₁ ++ a :: A₂) ++ (B₁ ++ -a :: B₂))) :
    WordJoined [(A₁ ++ a :: A₂) ++ (B₁ ++ -a :: B₂)]
      [(A₂ ++ c :: A₁) ++ (B₂ ++ -c :: B₁)] := by
  have hw : IsWord [(A₁ ++ a :: A₂) ++ [c], (B₁ ++ -a :: B₂) ++ [-c]] :=
    hW.of_perm_cons (by simpa using hc) (by simpa using hc') (by
      simp only [List.perm_iff_count, List.flatten_cons, List.flatten_nil, List.count_append,
        List.count_cons, List.count_nil]
      intro z
      omega)
  have e1 := eraseEdge hw (by simp)
  have e2 := rotate hw (by simp) (m := (A₂ ++ c :: A₁) ++ [a])
    (by simpa using (List.isRotated_append (l := A₁ ++ [a]) (l' := A₂ ++ [c])))
  have e3 := of_perm e2.isWord_right (by simp) (List.Perm.swap _ _ _)
  have e4 := rotate e3.isWord_right (by simp) (m := (B₂ ++ -c :: B₁) ++ [-a])
    (by simpa using (List.isRotated_append (l := B₁ ++ [-a]) (l' := B₂ ++ [-c])))
  have e5 := of_perm e4.isWord_right (by simp) (List.Perm.swap _ _ _)
  exact e1.symm.trans (e2.trans (e3.trans (e4.trans (e5.trans
    (eraseEdge e5.isWord_right (by simp))))))

/-- The word of two interlaced edges with four gaps. -/
def interlacedWord (a b : Letter.{u}) (P Q R S : List Letter.{u}) : List Letter.{u} :=
  a :: P ++ b :: Q ++ -a :: R ++ -b :: S

/-- An interlaced word, rotated, is an interlaced word with the two letters exchanged. -/
theorem interlacedWord_isRotated (a b : Letter.{u}) (P Q R S : List Letter.{u}) :
    interlacedWord a b P Q R S ~r interlacedWord b (-a) Q R S P := by
  simpa [interlacedWord] using
    (List.isRotated_append (l := a :: P) (l' := b :: Q ++ -a :: R ++ -b :: S))

/-- The gap after the second letter is merged with the next one. -/
theorem shift {P Q R S : List Letter.{u}} (hW : IsWord [interlacedWord a b P Q R S]) :
    ∃ y, WordJoined [interlacedWord a b P Q R S] [interlacedWord a y P [] (R ++ Q) S] := by
  obtain ⟨c, hc, hc'⟩ := Letter.exists_fresh (interlacedWord a b P Q R S)
  refine ⟨-c, ?_⟩
  have e1 := rotate_single hW (by simp [interlacedWord])
    (m := ((S ++ a :: P) ++ b :: Q) ++ ((-a :: R) ++ -b :: []))
    (by simpa [interlacedWord] using
      (List.isRotated_append (l := a :: P ++ b :: Q ++ -a :: R ++ [-b]) (l' := S)))
  have e2 := cutPaste e1.isWord_right (c := c)
    (by simp only [interlacedWord, List.mem_append, List.mem_cons] at hc ⊢; tauto)
    (by simp only [interlacedWord, List.mem_append, List.mem_cons] at hc' ⊢; tauto)
  have e3 := rotate_single e2.isWord_right (by simp)
    (m := interlacedWord a (-c) P [] (R ++ Q) S)
    (by simpa [interlacedWord] using
      (List.isRotated_append (l := Q ++ c :: S) (l' := a :: P ++ -c :: -a :: R)))
  exact e1.trans (e2.trans e3)

/-- Two interlaced edges become a handle in front of the four gaps. -/
theorem handle {P Q R S : List Letter.{u}} (hW : IsWord [interlacedWord a b P Q R S]) :
    ∃ x y, WordJoined [interlacedWord a b P Q R S]
      [x :: y :: -x :: -y :: (P ++ S ++ R ++ Q)] := by
  obtain ⟨y₁, e1⟩ := shift hW
  have e2 := rotate_single e1.isWord_right (by simp [interlacedWord])
    (interlacedWord_isRotated ..)
  obtain ⟨y₂, e3⟩ := shift e2.isWord_right
  have e4 := rotate_single e3.isWord_right (by simp [interlacedWord])
    (interlacedWord_isRotated ..)
  obtain ⟨y₃, e5⟩ := shift e4.isWord_right
  refine ⟨-y₃, y₂, e1.trans (e2.trans (e3.trans (e4.trans (e5.trans
    (rotate_single e5.isWord_right (by simp [interlacedWord]) ?_)))))⟩
  simpa [interlacedWord] using
    (List.isRotated_append (l := y₂ :: y₃ :: -y₂ :: (P ++ S ++ R ++ Q)) (l' := [-y₃]))

/-- A handle with other letters. -/
theorem relabel_handle {x y x' y' : Letter.{u}} {T : List Letter.{u}}
    (hW : IsWord [x :: y :: -x :: -y :: T]) (hW' : IsWord [x' :: y' :: -x' :: -y' :: T]) :
    WordJoined [x :: y :: -x :: -y :: T] [x' :: y' :: -x' :: -y' :: T] := by
  have hn := hW.nodup
  have hn' := hW'.nodup
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.nodup_cons,
    List.mem_cons, not_or] at hn hn'
  obtain ⟨⟨hxy, hxx, hxy', hxT⟩, ⟨hyx, hyy, hyT⟩, ⟨hxy'', hxT'⟩, hyT', -⟩ := hn
  obtain ⟨⟨gxy, gxx, gxy', gxT⟩, ⟨gyx, gyy, gyT⟩, ⟨gxy'', gxT'⟩, gyT', -⟩ := hn'
  let f : Letter.{u} → Letter.{u} := fun z =>
    if z = x then x' else if z = -x then -x' else if z = y then y' else if z = -y then -y' else z
  have fx : f x = x' := by simp [f]
  have fx' : f (-x) = -x' := by simp [f, Letter.neg_ne]
  have fy : f y = y' := by simp [f, Ne.symm hxy, hyx]
  have fy' : f (-y) = -y' := by
    simp [f, Ne.symm hxy', Ne.symm hxy'', Letter.neg_ne]
  have fT : ∀ z ∈ T, f z = z := fun z hz => by
    have h1 : z ≠ x := fun h => hxT (h ▸ hz)
    have h2 : z ≠ -x := fun h => hxT' (h ▸ hz)
    have h3 : z ≠ y := fun h => hyT (h ▸ hz)
    have h4 : z ≠ -y := fun h => hyT' (h ▸ hz)
    simp [f, h1, h2, h3, h4]
  have hmap : [x :: y :: -x :: -y :: T].map (List.map f) =
      [x' :: y' :: -x' :: -y' :: T] := by
    simp [fx, fy, fx', fy', List.map_congr_left fT]
  rw [← hmap]
  refine relabel hW (by simp) f (fun z hz => ?_) fun z hz w hw h => ?_
  · simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.mem_cons] at hz
    rcases hz with rfl | rfl | rfl | rfl | hz
    · rw [fx, fx']
    · rw [fy, fy']
    · rw [fx', neg_neg, fx, neg_neg]
    · rw [fy', neg_neg, fy, neg_neg]
    · have h1 := hW.neg_mem z (by simp [hz])
      simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.mem_cons,
        neg_inj] at h1
      rcases h1 with h1 | h1 | h1 | h1 | h1
      · exact absurd ((neg_eq_iff_eq_neg.1 h1) ▸ hz) hxT'
      · exact absurd ((neg_eq_iff_eq_neg.1 h1) ▸ hz) hyT'
      · exact absurd (h1 ▸ hz) hxT
      · exact absurd (h1 ▸ hz) hyT
      · rw [fT z hz, fT _ h1]
  · simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.mem_cons] at hz hw
    rcases hz with rfl | rfl | rfl | rfl | hz <;> rcases hw with rfl | rfl | rfl | rfl | hw <;>
      (try rw [fT _ hz] at h) <;> (try rw [fT _ hw] at h) <;>
      (try simp only [fx, fy, fx', fy'] at h) <;> grind

/-- A handle can stand at any place of the word. -/
theorem float {x y : Letter.{u}} {A B : List Letter.{u}}
    (hW : IsWord [x :: y :: -x :: -y :: (A ++ B)]) :
    ∃ x' y', WordJoined [x :: y :: -x :: -y :: (A ++ B)]
      [x' :: y' :: -x' :: -y' :: (B ++ A)] := by
  have hw : IsWord [interlacedWord x y A [] [] B] := hW.of_perm (by
    simp only [interlacedWord, List.perm_iff_count, List.flatten_cons, List.flatten_nil,
      List.count_append, List.count_cons, List.count_nil]
    intro z
    omega)
  obtain ⟨x₁, y₁, e1⟩ := handle hw
  have e2 : WordJoined [interlacedWord x y A [] [] B] [interlacedWord (-y) x B A [] []] := by
    refine rotate_single hw (by simp [interlacedWord]) ?_
    simpa [interlacedWord] using
      (List.isRotated_append (l := x :: A ++ [y, -x]) (l' := -y :: B))
  obtain ⟨x₂, y₂, e3⟩ := handle e2.isWord_right
  have e4 := relabel_handle e1.isWord_right (x' := x) (y' := y) (T := A ++ B ++ [] ++ [])
    (by simpa using hW)
  refine ⟨x₂, y₂, ?_⟩
  simpa using e4.symm.trans (e1.symm.trans (e2.trans e3))

end WordJoined

end CombinatorialMapB
