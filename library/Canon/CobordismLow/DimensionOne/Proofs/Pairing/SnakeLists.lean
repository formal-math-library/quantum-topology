import Canon.CobordismLow.DimensionOne.Proofs.Lists.Groupoid
import Canon.Lemmas.HigherCat.GammaOfFun

/-!
# The lists of the two snakes

With three names `a`, `b`, `c`, the snake over three levels goes up at `a`, turns back at `b` and
goes up at `c`; its mirror goes down at `c`, back up at `a` and down at `b`.  Over two levels the
halves of a snake are a strand next to a cup and a cap next to a strand, with two labels, and the
points between them have three labels.  Faces and labels relate these families strictly.

## Main definitions

* `Lists.Family.ofVec v`: one component with each label.
* `Lists.upSnake`, `Lists.downSnake` and their halves.
-/

open CategoryTheory HigherCat Simplicial

namespace CobordismLow.DimensionOne.Lists

variable {m m' k k' : ℕ}

/-- The family with one component for each label. -/
@[simps]
def Family.ofVec (v : Fin m → List (Pt k)) (hv : ∀ β, IsList (v β))
    (hs : (List.ofFn fun β => (v β).map site).flatten.Nodup) : Family m k where
  lists β := {v β}
  isList β l hl := Finset.mem_singleton.1 hl ▸ hv β
  nodup β l hl := by
    obtain rfl := Finset.mem_singleton.1 hl
    exact (List.nodup_flatten.1 hs).1 _ (List.mem_ofFn.2 ⟨β, rfl⟩)
  eq_of_site β β' l hl l' hl' p hp q hq e := by
    obtain rfl := Finset.mem_singleton.1 hl
    obtain rfl := Finset.mem_singleton.1 hl'
    have hd := List.pairwise_ofFn.1 (List.nodup_flatten.1 hs).2
    rcases lt_trichotomy β β' with h | rfl | h
    · exact absurd (e ▸ List.mem_map_of_mem hq) (hd h (List.mem_map_of_mem hp))
    · exact ⟨rfl, rfl⟩
    · exact absurd (e.symm ▸ List.mem_map_of_mem hp) (hd h (List.mem_map_of_mem hq))

open scoped Classical in
/-- The components with a label of an image are the pieces of those sent to it. -/
theorem Family.lists_pull_ofVec (v : Fin m → List (Pt k)) (hv hs)
    (φ : Fin m → Option (Fin m')) (θ : Fin (k' + 1) →o Fin (k + 1)) (β' : Fin m') :
    ((Family.ofVec v hv hs).pull φ θ).lists β' =
      (((List.finRange m).filter fun β => φ β == some β').flatMap fun β =>
        pieces θ (v β)).toFinset := by
  ext l
  simp [Family.mem_lists_pull]

open scoped Classical in
/-- Two images are equal when the pieces of each label are. -/
theorem Family.pull_ofVec_eq_pull_ofVec {n j : ℕ} {v : Fin m → List (Pt k)}
    {w : Fin n → List (Pt j)} {hv hs hw ht} {φ : Fin m → Option (Fin m')}
    {ψ : Fin n → Option (Fin m')} {θ : Fin (k' + 1) →o Fin (k + 1)}
    {η : Fin (k' + 1) →o Fin (j + 1)}
    (h : ∀ β', (((List.finRange m).filter fun β => φ β == some β').flatMap fun β =>
        pieces θ (v β)) =
      ((List.finRange n).filter fun β => ψ β == some β').flatMap fun β => pieces η (w β)) :
    (Family.ofVec v hv hs).pull φ θ = (Family.ofVec w hw ht).pull ψ η :=
  Family.ext (funext fun β' => by rw [lists_pull_ofVec, lists_pull_ofVec, h])

open scoped Classical in
/-- An image is a family with one component for each label when the pieces of each label are. -/
theorem Family.pull_ofVec_eq {v : Fin m → List (Pt k)} {w : Fin m' → List (Pt k')}
    {hv hs hw ht} {φ : Fin m → Option (Fin m')} {θ : Fin (k' + 1) →o Fin (k + 1)}
    (h : ∀ β', (((List.finRange m).filter fun β => φ β == some β').flatMap fun β =>
        pieces θ (v β)) = [w β']) :
    (Family.ofVec v hv hs).pull φ θ = Family.ofVec w hw ht :=
  Family.ext (funext fun β' => by rw [lists_pull_ofVec, h]; simp)

/-- The family without components. -/
@[simps]
def Family.empty (m k : ℕ) : Family m k where
  lists _ := ∅
  isList _ _ h := absurd h (Finset.notMem_empty _)
  nodup _ _ h := absurd h (Finset.notMem_empty _)
  eq_of_site _ _ _ h := absurd h (Finset.notMem_empty _)

open scoped Classical in
/-- Images of the family without components have none. -/
theorem Family.pull_empty (φ : Fin m → Option (Fin m')) (θ : Fin (k' + 1) →o Fin (k + 1)) :
    (Family.empty m k).pull φ θ = Family.empty m' k' :=
  Family.ext (funext fun β' => Finset.ext fun l => by simp [Family.mem_lists_pull])

open scoped Classical in
/-- An image is empty when no piece has a label. -/
theorem Family.pull_ofVec_eq_empty {v : Fin m → List (Pt k)} {hv hs}
    {φ : Fin m → Option (Fin m')} {θ : Fin (k' + 1) →o Fin (k + 1)}
    (h : ∀ β', (((List.finRange m).filter fun β => φ β == some β').flatMap fun β =>
        pieces θ (v β)) = []) :
    (Family.ofVec v hv hs).pull φ θ = Family.empty m' k' :=
  Family.ext (funext fun β' => by rw [lists_pull_ofVec, h]; simp)

/-- An upward crossing. -/
abbrev upAt {k : ℕ} (i : Fin (k + 1)) (a : Name) : Pt k := ((i, true), a)

/-- A downward crossing. -/
abbrev downAt {k : ℕ} (i : Fin (k + 1)) (a : Name) : Pt k := ((i, false), a)

variable {a b c : Name}

/-- A point crossing the level. -/
def singlePoint (s : Bool) (a : Name) : Family 1 0 :=
  Family.ofVec ![[((0, s), a)]]
    (Fin.forall_fin_one.2 ⟨⟨Mark.inn (0, s), Mark.out (0, s), by cases s <;> decide,
      by cases s <;> decide, rfl, rfl⟩, by cases s <;> rfl⟩)
    (by simp)

/-- A straight component over two levels. -/
def singleStrand (s : Bool) (a a' : Name) : Family 1 1 :=
  Family.ofVec
    ![if s then [upAt 0 a, upAt 1 a'] else [downAt 1 a', downAt 0 a]]
    (Fin.forall_fin_one.2 (by
      cases s
      · exact ⟨⟨2, 0, by decide, by decide, rfl, rfl, rfl⟩, rfl⟩
      · exact ⟨⟨0, 2, by decide, by decide, rfl, rfl, rfl⟩, rfl⟩))
    (by cases s <;> simp [site])

/-- The cap over two levels. -/
def capFamily (hab : a ≠ b) : Family 1 1 :=
  Family.ofVec ![[upAt 0 a, downAt 0 b]]
    (Fin.forall_fin_one.2 ⟨⟨0, 0, by decide, by decide, rfl, rfl, rfl⟩, rfl⟩)
    (by simp [site, hab])

/-- The two points at the start of the cap. -/
def capPoints (hab : a ≠ b) : Family 2 0 :=
  Family.ofVec ![[upAt 0 a], [downAt 0 b]]
    (Fin.forall_fin_two.2
      ⟨⟨⟨0, 1, by decide, by decide, rfl, rfl⟩, rfl⟩,
        ⟨⟨1, 0, by decide, by decide, rfl, rfl⟩, rfl⟩⟩)
    (by simp [site, hab])

/-- The three points in the middle of the upward snake. -/
def upPoints (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : Family 3 0 :=
  Family.ofVec ![[upAt 0 a], [downAt 0 b], [upAt 0 c]]
    (by
      intro β
      fin_cases β
      · exact ⟨⟨0, 1, by decide, by decide, rfl, rfl⟩, rfl⟩
      · exact ⟨⟨1, 0, by decide, by decide, rfl, rfl⟩, rfl⟩
      · exact ⟨⟨0, 1, by decide, by decide, rfl, rfl⟩, rfl⟩)
    (by simp [site, hab, hac, hbc])

/-- The lower half of the upward snake: a strand and a cup. -/
def upLower (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : Family 2 1 :=
  Family.ofVec ![[upAt 0 a, upAt 1 a], [downAt 1 b, upAt 1 c]]
    (Fin.forall_fin_two.2
      ⟨⟨⟨0, 2, by decide, by decide, rfl, rfl, rfl⟩, rfl⟩,
        ⟨⟨2, 2, by decide, by decide, rfl, rfl, rfl⟩, rfl⟩⟩)
    (by simp [site, hab, hac, hbc])

/-- The upper half of the upward snake: a cap and a strand. -/
def upUpper (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : Family 2 1 :=
  Family.ofVec ![[upAt 0 a, downAt 0 b], [upAt 0 c, upAt 1 c]]
    (Fin.forall_fin_two.2
      ⟨⟨⟨0, 0, by decide, by decide, rfl, rfl, rfl⟩, rfl⟩,
        ⟨⟨0, 2, by decide, by decide, rfl, rfl, rfl⟩, rfl⟩⟩)
    (by simp [site, hab, hac, hbc])

/-- The upward snake. -/
def upSnake (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : Family 1 2 :=
  Family.ofVec ![[upAt 0 a, upAt 1 a, downAt 1 b, upAt 1 c, upAt 2 c]]
    (Fin.forall_fin_one.2
      ⟨⟨0, 3, by decide, by decide, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩)
    (by simp [site, hab, hac, hbc])

/-- The three points in the middle of the downward snake. -/
def downPoints (hca : c ≠ a) (hcb : c ≠ b) (hab : a ≠ b) : Family 3 0 :=
  Family.ofVec ![[downAt 0 c], [upAt 0 a], [downAt 0 b]]
    (by
      intro β
      fin_cases β
      · exact ⟨⟨1, 0, by decide, by decide, rfl, rfl⟩, rfl⟩
      · exact ⟨⟨0, 1, by decide, by decide, rfl, rfl⟩, rfl⟩
      · exact ⟨⟨1, 0, by decide, by decide, rfl, rfl⟩, rfl⟩)
    (by simp [site, hca, hcb, hab])

/-- The lower half of the downward snake: a cup and a strand. -/
def downLower (hca : c ≠ a) (hcb : c ≠ b) (hab : a ≠ b) : Family 2 1 :=
  Family.ofVec ![[downAt 1 c, upAt 1 a], [downAt 1 b, downAt 0 b]]
    (Fin.forall_fin_two.2
      ⟨⟨⟨2, 2, by decide, by decide, rfl, rfl, rfl⟩, rfl⟩,
        ⟨⟨2, 0, by decide, by decide, rfl, rfl, rfl⟩, rfl⟩⟩)
    (by simp [site, hca, hcb, hab])

/-- The upper half of the downward snake: a strand and a cap. -/
def downUpper (hca : c ≠ a) (hcb : c ≠ b) (hab : a ≠ b) : Family 2 1 :=
  Family.ofVec ![[downAt 1 c, downAt 0 c], [upAt 0 a, downAt 0 b]]
    (Fin.forall_fin_two.2
      ⟨⟨⟨2, 0, by decide, by decide, rfl, rfl, rfl⟩, rfl⟩,
        ⟨⟨0, 0, by decide, by decide, rfl, rfl, rfl⟩, rfl⟩⟩)
    (by simp [site, hca, hcb, hab])

/-- The downward snake. -/
def downSnake (hca : c ≠ a) (hcb : c ≠ b) (hab : a ≠ b) : Family 1 2 :=
  Family.ofVec ![[downAt 2 c, downAt 1 c, upAt 1 a, downAt 1 b, downAt 0 b]]
    (Fin.forall_fin_one.2
      ⟨⟨3, 0, by decide, by decide, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩)
    (by simp [site, hca, hcb, hab])

/-- The map of levels of a coface. -/
abbrev faceLevels (k : ℕ) (i : Fin (k + 2)) : Fin (k + 1) →o Fin (k + 2) :=
  (SimplexCategory.δ i).toOrderHom

/-- The map of levels of the codegeneracy to one level. -/
abbrev degLevels : Fin 2 →o Fin 1 :=
  (SimplexCategory.σ (0 : Fin 1)).toOrderHom

section Cap

variable {hab : a ≠ b}

/-- The cap starts at the fold of its two points. -/
theorem capFamily_face_one : (capFamily hab).pull some (faceLevels 0 1) =
    (capPoints hab).pull (labelMap (SegalGamma.ofFun ![1, 1])) OrderHom.id :=
  Family.pull_ofVec_eq_pull_ofVec (Fin.forall_fin_one.2 rfl)

/-- The cap ends in the family without components. -/
theorem capFamily_face_zero : (capFamily hab).pull some (faceLevels 0 0) = Family.empty 1 0 :=
  Family.pull_ofVec_eq_empty (Fin.forall_fin_one.2 rfl)

/-- The first point of the cap. -/
theorem capPoints_first :
    (capPoints hab).pull (labelMap (SegalGamma.segalMorphism 2 0)) OrderHom.id =
      singlePoint true a :=
  Family.pull_ofVec_eq (Fin.forall_fin_one.2 rfl)

/-- The second point of the cap. -/
theorem capPoints_second :
    (capPoints hab).pull (labelMap (SegalGamma.segalMorphism 2 1)) OrderHom.id =
      singlePoint false b :=
  Family.pull_ofVec_eq (Fin.forall_fin_one.2 rfl)

/-- The ends of a straight component. -/
theorem singleStrand_faces (s : Bool) (x y : Name) :
    (singleStrand s x y).pull some (faceLevels 0 1) = singlePoint s x ∧
      (singleStrand s x y).pull some (faceLevels 0 0) = singlePoint s y :=
  ⟨Family.pull_ofVec_eq (Fin.forall_fin_one.2 (by cases s <;> rfl)),
    Family.pull_ofVec_eq (Fin.forall_fin_one.2 (by cases s <;> rfl))⟩

open scoped Classical in
/-- A straight component is renamed to any other with the same direction. -/
noncomputable def renameStrand (s : Bool) (x y x' y' : Name) :
    singleStrand s x y ⟶ singleStrand s x' y' where
  toFun p := if p ∈ (singleStrand s x y).points then (p.1, if p.1.1 = 0 then x' else y') else p
  mark_eq p := by split_ifs <;> rfl
  outside p hp := if_neg hp
  image_lists β := by
    have hβ : β = 0 := Subsingleton.elim _ _
    subst hβ
    cases s <;>
      simp [singleStrand, Family.points]
  injOn p hp q hq e := by
    simp only [if_pos hp, if_pos hq, Prod.mk.injEq] at e
    obtain ⟨β, l, hl, hpl⟩ := hp
    obtain ⟨β', l', hl', hql⟩ := hq
    have hβ : β = 0 := Subsingleton.elim _ _
    have hβ' : β' = 0 := Subsingleton.elim _ _
    subst hβ hβ'
    cases s <;> simp [singleStrand] at hl hl' <;> subst hl hl' <;>
      simp at hpl hql <;> rcases hpl with rfl | rfl <;> rcases hql with rfl | rfl <;>
      simp at e ⊢

end Cap

section Up

variable {hab : a ≠ b} {hac : a ≠ c} {hbc : b ≠ c}

/-- The first step of the upward snake is the fold of its lower half. -/
theorem upSnake_face_two : (upSnake hab hac hbc).pull some (faceLevels 1 2) =
    (upLower hab hac hbc).pull (labelMap (SegalGamma.ofFun ![1, 1])) OrderHom.id :=
  Family.pull_ofVec_eq_pull_ofVec (Fin.forall_fin_one.2 rfl)

/-- The second step of the upward snake is the fold of its upper half. -/
theorem upSnake_face_zero : (upSnake hab hac hbc).pull some (faceLevels 1 0) =
    (upUpper hab hac hbc).pull (labelMap (SegalGamma.ofFun ![1, 1])) OrderHom.id :=
  Family.pull_ofVec_eq_pull_ofVec (Fin.forall_fin_one.2 rfl)

/-- The composite of the upward snake is straight. -/
theorem upSnake_face_one :
    (upSnake hab hac hbc).pull some (faceLevels 1 1) = singleStrand true a c :=
  Family.pull_ofVec_eq (Fin.forall_fin_one.2 rfl)

/-- The lower half of the upward snake ends at the three points. -/
theorem upLower_target : (upLower hab hac hbc).pull some (faceLevels 0 0) =
    (upPoints hab hac hbc).pull (labelMap (SegalGamma.ofFun ![1, 2, 2])) OrderHom.id :=
  Family.pull_ofVec_eq_pull_ofVec (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)

/-- The upper half of the upward snake starts at the three points. -/
theorem upUpper_source : (upUpper hab hac hbc).pull some (faceLevels 0 1) =
    (upPoints hab hac hbc).pull (labelMap (SegalGamma.ofFun ![1, 1, 2])) OrderHom.id :=
  Family.pull_ofVec_eq_pull_ofVec (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)

/-- The first label of the lower half of the upward snake carries a strand. -/
theorem upLower_first :
    (upLower hab hac hbc).pull (labelMap (SegalGamma.segalMorphism 2 0)) OrderHom.id =
      singleStrand true a a :=
  Family.pull_ofVec_eq (Fin.forall_fin_one.2 rfl)

/-- The second label of the upper half of the upward snake carries a strand. -/
theorem upUpper_second :
    (upUpper hab hac hbc).pull (labelMap (SegalGamma.segalMorphism 2 1)) OrderHom.id =
      singleStrand true c c :=
  Family.pull_ofVec_eq (Fin.forall_fin_one.2 rfl)

/-- The first label of the upper half of the upward snake carries the cap. -/
theorem upUpper_first :
    (upUpper hab hac hbc).pull (labelMap (SegalGamma.segalMorphism 2 0)) OrderHom.id =
      capFamily hab :=
  Family.pull_ofVec_eq (Fin.forall_fin_one.2 rfl)

/-- The first two of the three points of the upward snake are those of the cap. -/
theorem upPoints_pair :
    (upPoints hab hac hbc).pull (labelMap (SegalGamma.ofFun ![1, 2, 0])) OrderHom.id =
      capPoints hab :=
  Family.pull_ofVec_eq (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)

/-- The last of the three points of the upward snake. -/
theorem upPoints_last :
    (upPoints hab hac hbc).pull (labelMap (SegalGamma.segalMorphism 3 2)) OrderHom.id =
      singlePoint true c :=
  Family.pull_ofVec_eq (Fin.forall_fin_one.2 rfl)

/-- The cup of the upward snake starts in the family without components. -/
theorem upLower_source_second : ((upLower hab hac hbc).pull some (faceLevels 0 1)).pull
    (labelMap (SegalGamma.segalMorphism 2 1)) OrderHom.id = Family.empty 1 0 := by
  rw [upLower, Family.pull_pull]
  exact Family.pull_ofVec_eq_empty (Fin.forall_fin_one.2 rfl)

end Up

section Down

variable {hca : c ≠ a} {hcb : c ≠ b} {hab : a ≠ b}

/-- The first step of the downward snake is the fold of its lower half. -/
theorem downSnake_face_two : (downSnake hca hcb hab).pull some (faceLevels 1 2) =
    (downLower hca hcb hab).pull (labelMap (SegalGamma.ofFun ![1, 1])) OrderHom.id :=
  Family.pull_ofVec_eq_pull_ofVec (Fin.forall_fin_one.2 rfl)

/-- The second step of the downward snake is the fold of its upper half. -/
theorem downSnake_face_zero : (downSnake hca hcb hab).pull some (faceLevels 1 0) =
    (downUpper hca hcb hab).pull (labelMap (SegalGamma.ofFun ![1, 1])) OrderHom.id :=
  Family.pull_ofVec_eq_pull_ofVec (Fin.forall_fin_one.2 rfl)

/-- The composite of the downward snake is straight. -/
theorem downSnake_face_one :
    (downSnake hca hcb hab).pull some (faceLevels 1 1) = singleStrand false b c :=
  Family.pull_ofVec_eq (Fin.forall_fin_one.2 rfl)

/-- The lower half of the downward snake ends at the three points. -/
theorem downLower_target : (downLower hca hcb hab).pull some (faceLevels 0 0) =
    (downPoints hca hcb hab).pull (labelMap (SegalGamma.ofFun ![1, 1, 2])) OrderHom.id :=
  Family.pull_ofVec_eq_pull_ofVec (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)

/-- The upper half of the downward snake starts at the three points. -/
theorem downUpper_source : (downUpper hca hcb hab).pull some (faceLevels 0 1) =
    (downPoints hca hcb hab).pull (labelMap (SegalGamma.ofFun ![1, 2, 2])) OrderHom.id :=
  Family.pull_ofVec_eq_pull_ofVec (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)

/-- The second label of the lower half of the downward snake carries a strand. -/
theorem downLower_second :
    (downLower hca hcb hab).pull (labelMap (SegalGamma.segalMorphism 2 1)) OrderHom.id =
      singleStrand false b b :=
  Family.pull_ofVec_eq (Fin.forall_fin_one.2 rfl)

/-- The first label of the upper half of the downward snake carries a strand. -/
theorem downUpper_first :
    (downUpper hca hcb hab).pull (labelMap (SegalGamma.segalMorphism 2 0)) OrderHom.id =
      singleStrand false c c :=
  Family.pull_ofVec_eq (Fin.forall_fin_one.2 rfl)

/-- The second label of the upper half of the downward snake carries the cap. -/
theorem downUpper_second :
    (downUpper hca hcb hab).pull (labelMap (SegalGamma.segalMorphism 2 1)) OrderHom.id =
      capFamily hab :=
  Family.pull_ofVec_eq (Fin.forall_fin_one.2 rfl)

/-- The last two of the three points of the downward snake are those of the cap. -/
theorem downPoints_pair :
    (downPoints hca hcb hab).pull (labelMap (SegalGamma.ofFun ![0, 1, 2])) OrderHom.id =
      capPoints hab :=
  Family.pull_ofVec_eq (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)

/-- The first of the three points of the downward snake. -/
theorem downPoints_first :
    (downPoints hca hcb hab).pull (labelMap (SegalGamma.segalMorphism 3 0)) OrderHom.id =
      singlePoint false c :=
  Family.pull_ofVec_eq (Fin.forall_fin_one.2 rfl)

/-- The cup of the downward snake starts in the family without components. -/
theorem downLower_source_first : ((downLower hca hcb hab).pull some (faceLevels 0 1)).pull
    (labelMap (SegalGamma.segalMorphism 2 0)) OrderHom.id = Family.empty 1 0 := by
  rw [downLower, Family.pull_pull]
  exact Family.pull_ofVec_eq_empty (Fin.forall_fin_one.2 rfl)

end Down

/-- A straight component with one name is degenerate. -/
theorem singlePoint_pull_degLevels (s : Bool) :
    (singlePoint s a).pull some degLevels = singleStrand s a a :=
  Family.pull_ofVec_eq (Fin.forall_fin_one.2 (by cases s <;> rfl))

end CobordismLow.DimensionOne.Lists
