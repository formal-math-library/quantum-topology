import Canon.Lemmas.ComparisonTheorems.TCPresentation.FamilyExtension
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Points.LevelFamily

/-!
# Words for the cells of points

Every cell of a point of a level diagram is a functor of the spine of the point: a product, over the
colours of the cell, of composites of cells of the spine.  It depends only on the cells of the spine
of these colours between the two indices, and it is right exact in each of them.

## Main definitions

* `ComparisonTheorems.TCPresentation.Points.Word`: a functor of the spine that gives a cell.
* `ComparisonTheorems.TCPresentation.Points.words`: a choice of such functors.
-/

universe w

noncomputable section

open CategoryTheory CategoryTheory.Limits Canon

namespace ComparisonTheorems.TCPresentation.Points

variable {k : Type w} [Field k] {n r N : ℕ}

/-- Induction on subsets, by splitting off an element. -/
theorem colour_induction {Q : (Fin n → Bool) → Prop} (h₀ : ∀ E, IsColourEmpty E → Q E)
    (h₁ : ∀ t S, S t = true → Q (removeColour t S) → Q S) (S : Fin n → Bool) : Q S := by
  have key : ∀ b ≤ n, ∀ S : Fin n → Bool, ColourBelow b S → Q S := by
    intro b
    induction b with
    | zero => exact fun _ S hS => h₀ S hS.isColourEmpty
    | succ b ih =>
      intro hb S hS
      by_cases h : S ⟨b, hb⟩ = true
      · exact h₁ _ S h (ih (Nat.le_of_succ_le hb) _ (ColourBelow.removeColour (t := ⟨b, hb⟩) hS))
      · exact ih (Nat.le_of_succ_le hb) S (hS.of_succ fun i hi => by
          obtain rfl : i = ⟨b, hb⟩ := Fin.ext hi
          simpa using h)
  exact key n le_rfl S (colourBelow S)

/-- The cell of a point at the subset `S` and the indices `i ≤ j` depends on the cell numbered `q`
of its spine if the colour of this cell is in `S` and it lies between `i` and `j`. -/
def Uses (e : Fin N ≃ Fin n × Fin r) (S : Fin n → Bool) (i j : Fin (r + 1)) (q : Fin N) : Prop :=
  S (e q).1 = true ∧ Fin.val i ≤ (e q).2 ∧ Fin.val (e q).2 < Fin.val j

variable (L : LevelData k n (Fin (r + 1))) (e : Fin N ≃ Fin n × Fin r)

/-- A *word* for the cells of points at the subset `S` and the indices `i ≤ j`: a functor of the
spine that gives this cell. -/
structure Word (S : Fin n → Bool) (i j : Fin (r + 1)) (h : i ≤ j) where
  /-- The functor of the spine. -/
  functor : (levelFamily L e).total ⥤ big ((L.collage S).hom i j h)
  /-- It gives the cell of a point. -/
  iso : LevelPoint.bigSpine L e ⋙ functor ≅ LevelPoint.cell L S h
  /-- It depends only on the relevant cells of the spine. -/
  dependsOn : DependsOn k (Uses e S i j) functor

namespace Word

/-- The values of a word on the spines of points, as cells. -/
def app {S : Fin n → Bool} {i j : Fin (r + 1)} {h : i ≤ j} (a : Word L e S i j h)
    (x : LevelPoint L) : (down _).obj (a.functor.obj ((LevelPoint.bigSpine L e).obj x)) ≅
      (x.point S).cell i j h :=
  (down _).mapIso (a.iso.app x)

variable {L e} in
/-- The values of a word on the spines of points are natural. -/
theorem app_naturality {S : Fin n → Bool} {i j : Fin (r + 1)} {h : i ≤ j} (a : Word L e S i j h)
    {x y : LevelPoint L} (f : x ⟶ y) :
    (down _).map (a.functor.map ((LevelPoint.bigSpine L e).map f)) ≫ (a.app L e y).hom =
      (a.app L e x).hom ≫ (f.app S).app i j h :=
  a.iso.hom.naturality f

/-- A word for the composites of the cells given by two words. -/
theorem nonempty_comp {S : Fin n → Bool} {i j l : Fin (r + 1)} {h : i ≤ j} {h' : j ≤ l}
    (a : Word L e S i j h) (b : Word L e S j l h') : Nonempty (Word L e S i l (h.trans h')) := by
  refine ⟨⟨a.functor.prod' b.functor ⋙ Functor.uncurry.obj (bigBifunctor ((L.collage S).comp h h')),
    NatIso.ofComponents (fun x => (up _).mapIso ((L.collage S).mulIso h h' (a.app L e x)
      (b.app L e x) ≪≫ (x.point S).compIso h h')) fun {x y} f => ?_, ?_⟩⟩
  · change (L.collage S).mulHom h h'
        ((down _).map (a.functor.map ((LevelPoint.bigSpine L e).map f)))
        ((down _).map (b.functor.map ((LevelPoint.bigSpine L e).map f))) ≫
          (L.collage S).mulHom h h' (a.app L e y).hom (b.app L e y).hom ≫
            ((y.point S).compIso h h').hom =
      ((L.collage S).mulHom h h' (a.app L e x).hom (b.app L e x).hom ≫
        ((x.point S).compIso h h').hom) ≫ (f.app S).app i l (h.trans h')
    rw [Collage.mulHom_comp_assoc, app_naturality, app_naturality, Category.assoc,
      PointHom.comp_comm, Collage.mulHom_comp_assoc]
  · exact a.dependsOn.prod
      (fun q => by
        have := Fin.le_def.1 h
        have := Fin.le_def.1 h'
        unfold Uses
        constructor
        · rintro ⟨h₁, h₂, h₃⟩
          rcases lt_or_ge (Fin.val (e q).2) (Fin.val j) with h | h
          · exact .inl ⟨h₁, h₂, h⟩
          · exact .inr ⟨h₁, h, h₃⟩
        · rintro (⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩)
          · exact ⟨h₁, h₂, by omega⟩
          · exact ⟨h₁, by omega, h₃⟩)
      (fun q hq hq' => absurd hq.2.2 (not_lt.2 hq'.2.1)) b.dependsOn
      (rexBifunctors_bigBifunctor ((L.collage S).rightExactLinear_left h h')
        ((L.collage S).rightExactLinear_right h h'))

/-- The word for the products of the cells given by two words. -/
def prod {T U W : Fin n → Bool} (s : IsColourSum T U W) {i j : Fin (r + 1)} {h : i ≤ j}
    (a : Word L e T i j h) (b : Word L e U i j h) : Word L e W i j h where
  functor := a.functor.prod' b.functor ⋙
    Functor.uncurry.obj (bigBifunctor ((L.prod s).functor i j h))
  iso := NatIso.ofComponents (fun x => (up _).mapIso ((L.prod s).mapIso h (a.app L e x)
      (b.app L e x) ≪≫ x.mulIso s h)) fun {x y} f => by
    change (L.prod s).map h ((down _).map (a.functor.map ((LevelPoint.bigSpine L e).map f)))
        ((down _).map (b.functor.map ((LevelPoint.bigSpine L e).map f))) ≫
          (L.prod s).map h (a.app L e y).hom (b.app L e y).hom ≫ (y.mulIso s h).hom =
      ((L.prod s).map h (a.app L e x).hom (b.app L e x).hom ≫ (x.mulIso s h).hom) ≫
        (f.app W).app i j h
    rw [CollageProduct.map_comp_assoc, app_naturality, app_naturality, Category.assoc,
      LevelPoint.Hom.mulIso_comm, CollageProduct.map_comp_assoc]
  dependsOn := a.dependsOn.prod
    (fun q => by
      have := (s (e q).1).2
      unfold Uses
      rw [this, Bool.or_eq_true]
      tauto)
    (fun q hq hq' => by simpa [hq.1, hq'.1] using (s (e q).1).1) b.dependsOn
    (rexBifunctors_bigBifunctor ((L.prod s).rightExactLinear_left i j h)
      ((L.prod s).rightExactLinear_right i j h))

/-- A word for the units of a collage. -/
theorem nonempty_unit (S : Fin n → Bool) (i : Fin (r + 1)) : Nonempty (Word L e S i i le_rfl) :=
  ⟨⟨(Functor.const _).obj ((up _).obj ((L.collage S).unit i)),
    NatIso.ofComponents (fun x => (up _).mapIso ((x.point S).unitIso i)) fun f =>
      (Category.id_comp _).trans ((f.app S).unit_comm i).symm,
    (dependsOn_const _).congr fun _ => ⟨False.elim, fun hq => absurd hq.2.1 (not_le.2 hq.2.2)⟩⟩⟩

/-- The word for the unit objects. -/
def one {E : Fin n → Bool} (hE : IsColourEmpty E) {i j : Fin (r + 1)} (h : i ≤ j) :
    Word L e E i j h where
  functor := (Functor.const _).obj ((up _).obj ((L.one hE).cell i j h))
  iso := NatIso.ofComponents (fun x => (up _).mapIso (x.oneIso hE h)) fun f =>
    (Category.id_comp _).trans (f.oneIso_comm hE h).symm
  dependsOn := (dependsOn_const _).congr fun q =>
    ⟨False.elim, fun hq => by simpa [hE (e q).1] using hq.1⟩

/-- The word for a cell of the spine. -/
def atom (q : Fin N) : Word L e (singleColour (e q).1) (e q).2.castSucc (e q).2.succ
    Fin.castSucc_lt_succ.le where
  functor := Pi.eval _ q
  iso := Iso.refl _
  dependsOn := (dependsOn_eval q).congr fun q' => by
    unfold Uses singleColour
    rw [decide_eq_true_eq, Fin.val_castSucc, Fin.val_succ]
    constructor
    · rintro rfl
      exact ⟨rfl, le_rfl, Nat.lt_succ_self _⟩
    · rintro ⟨h₁, h₂, h₃⟩
      exact e.injective (Prod.ext h₁ (Fin.ext (by omega)))

/-- There is a word for every cell. -/
theorem nonempty (S : Fin n → Bool) (i j : Fin (r + 1)) (h : i ≤ j) :
    Nonempty (Word L e S i j h) := by
  have key : ∀ p : Fin n × Fin r, Nonempty (Word L e (singleColour p.1) p.2.castSucc p.2.succ
      Fin.castSucc_lt_succ.le) := e.surjective.forall.2 fun q => ⟨atom L e q⟩
  have single : ∀ (t : Fin n) (i j : Fin (r + 1)) (h : i ≤ j),
      Nonempty (Word L e (singleColour t) i j h) := by
    intro t i j
    induction j using Fin.induction with
    | zero =>
      intro h
      obtain rfl := Fin.le_zero_iff.1 h
      exact nonempty_unit L e _ _
    | succ b ih =>
      intro h
      by_cases hb : i ≤ b.castSucc
      · obtain ⟨a⟩ := ih hb
        obtain ⟨a'⟩ := key (t, b)
        exact nonempty_comp L e a a'
      · obtain rfl : i = b.succ := le_antisymm h (Fin.castSucc_lt_iff_succ_le.1 (not_le.1 hb))
        exact nonempty_unit L e _ _
  induction S using colour_induction with
  | h₀ E hE => exact ⟨one L e hE h⟩
  | h₁ t S ht ih =>
    obtain ⟨a⟩ := ih
    obtain ⟨b⟩ := single t i j h
    exact ⟨prod L e (isColourSum_removeColour ht) b a⟩

end Word

/-- Different elements give different subsets. -/
theorem singleColour_injective : Function.Injective (singleColour (n := n)) := fun t t' h => by
  simpa [singleColour] using congrFun h t

/-- There are words for all cells, which for a cell of the spine give this cell. -/
theorem exists_words : ∃ w : ∀ S i j h, Word L e S i j h,
    ∀ q, w _ _ _ Fin.castSucc_lt_succ.le = Word.atom L e q := by
  obtain ⟨w, hw⟩ := exists_extend_of_injective
    (X := {x : (Fin n → Bool) × Fin (r + 1) × Fin (r + 1) // x.2.1 ≤ x.2.2})
    (W := fun x => Word L e x.1.1 x.1.2.1 x.1.2.2 x.2) (fun x => Word.nonempty L e _ _ _ _)
    (ι := fun q =>
      ⟨(singleColour (e q).1, (e q).2.castSucc, (e q).2.succ), Fin.castSucc_lt_succ.le⟩)
    (fun q q' h => e.injective (Prod.ext
      (singleColour_injective (congrArg (fun x => x.1.1) h))
      (Fin.succ_injective _ (congrArg (fun x => x.1.2.2) h)))) (Word.atom L e)
  exact ⟨fun S i j h => w ⟨(S, i, j), h⟩, hw⟩

/-- Words for all cells of the points of a level diagram. -/
def words (S : Fin n → Bool) {i j : Fin (r + 1)} (h : i ≤ j) : Word L e S i j h :=
  (exists_words L e).choose S i j h

/-- The word for a cell of the spine gives this cell. -/
theorem words_atom (q : Fin N) :
    words L e (singleColour (e q).1) Fin.castSucc_lt_succ.le = Word.atom L e q :=
  (exists_words L e).choose_spec q

end ComparisonTheorems.TCPresentation.Points
