/-
The front 2-spherical trace of a pivotal 2-category as a left planar trace.
-/
import Canon.Lemmas.Bicategory.Semistrict.Reverse
import Canon.Lemmas.Checks.Semistrict.LeftTrace

/-!
# The front 2-spherical trace as a left planar trace

The front 2-spherical trace of a 2-endomorphism `α` of `f : A ⟶ X` is defined as the right planar
trace of `e_{X#} ∘ (X# ⊠ α)`.  It is also the left planar trace of `(A# ⊠ α) ∘ i_A`, the
counterpart for the front trace of Proposition 2.2.9 of Douglas and Reutter.

Every 2-endomorphism of a 1-morphism between dual objects is, up to an isomorphism of 1-morphisms,
the right mate `α#` of some `α`, and the front trace of `α#` is the back trace of `α`.  The left
planar trace of `α#` is the right mate of the right planar trace of `α`: the counit of the chosen
adjunction is carried by the twist to the counit of the pair of right mates.  So the front trace
does not change when a 2-endomorphism is replaced by its left planar trace.

## Main results

* `rightMate_leftTrace_unfold`: the left planar trace of a right mate under the fold.
* `frontTrace_leftTrace`: the front trace of the left planar trace.
* `frontTrace_eq_leftTrace`: the front 2-spherical trace as a left planar trace.
-/

noncomputable section

open CategoryTheory Bicategory Bicategory.SemistrictMonoidal

namespace Checks.CircularTraces

open Word Pivotal

universe w v u

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B] {M : SemistrictMonoidal B}
  {P : M.PlanarPivotal} (V : Pivotal P) {A X Y : B}

/-- Bending on the left with the fold of `A` is an equivalence. -/
theorem isEquivalence_tensorLeft_ev (Y A : B) :
    (M.tensorLeft A ⋙ postcomp _ (V.ev A) :
      (Y ⟶ V.dualObj A) ⥤ (M.tensorObj A Y ⟶ M.tensorUnit)).IsEquivalence :=
  isEquivalence_tensorLeft_comp_postcomp (V.ev A) (V.coev A) (V.cuspD A).symm (V.cuspC A).symm

/-- The 1-morphism of a word under the fold of `A`. -/
theorem eval_underFold_heq (w : M.Word [Y] [V.dualObj A]) :
    HEq ((w.tensL [A]).append (V.evWord A)).eval
      ((M.tensorLeft A ⋙ postcomp _ (V.ev A)).obj w.eval) :=
  (heq_of_eq (eval_append _ _)).trans (comp_heq_comp rfl rfl rfl (eval_tensL_heq [A] w)
    (eval_letter (a := [A, V.dualObj A]) (c := []) (V.ev A)))

/-- A cell under the fold of `A` is the bent 2-morphism. -/
theorem underFold_heq {w w' : M.Word [Y] [V.dualObj A]} (c : Cell w w') :
    HEq (Cell.post (Cell.tensL [A] c) (V.evWord A))
      ((M.tensorLeft A ⋙ postcomp _ (V.ev A)).map c) :=
  (Cell.post_heq _ _).trans (whiskerRight_cell_heq rfl rfl rfl (eval_tensL_heq [A] w)
    (eval_tensL_heq [A] w') (Cell.tensL_heq [A] c)
    (eval_letter (a := [A, V.dualObj A]) (c := []) (V.ev A)))

/-- Cells that agree under the fold of `A` are equal. -/
theorem underFold_injective {w w' : M.Word [Y] [V.dualObj A]} {c c' : Cell w w'}
    (h : Cell.post (Cell.tensL [A] c) (V.evWord A) =
      Cell.post (Cell.tensL [A] c') (V.evWord A)) : c = c' :=
  (isEquivalence_tensorLeft_ev V Y A).faithful.map_injective
    (eq_of_heq ((underFold_heq V c).symm.trans ((heq_of_eq h).trans (underFold_heq V c'))))

/-- Every cell between two words under the fold of `A` is one of the two words. -/
theorem exists_underFold {w w' : M.Word [Y] [V.dualObj A]}
    (c : Cell ((w.tensL [A]).append (V.evWord A)) ((w'.tensL [A]).append (V.evWord A))) :
    ∃ c' : Cell w w', Cell.post (Cell.tensL [A] c') (V.evWord A) = c := by
  obtain ⟨c', hc'⟩ := (isEquivalence_tensorLeft_ev V Y A).full.map_surjective
    (eqToHom (eq_of_heq (eval_underFold_heq V w).symm) ≫ c ≫
      eqToHom (eq_of_heq (eval_underFold_heq V w')))
  exact ⟨c', eq_of_heq ((underFold_heq V c').trans ((heq_of_eq hc').trans
    (eqToHom_conj_cell_heq _ _ _)))⟩

/-- The fold of `A` preserves vertical composites of cells. -/
theorem underFold_comp {w w' w'' : M.Word [Y] [V.dualObj A]} (c : Cell w w') (c' : Cell w' w'') :
    Cell.post (Cell.tensL [A] (c ≫ c' : Cell w w'')) (V.evWord A) =
      Cell.post (Cell.tensL [A] c) (V.evWord A) ≫ Cell.post (Cell.tensL [A] c') (V.evWord A) :=
  eq_of_heq ((underFold_heq V _).trans ((heq_of_eq (Functor.map_comp _ c c')).trans
    (comp_cell_heq rfl rfl (eval_underFold_heq V w) (eval_underFold_heq V w')
      (eval_underFold_heq V w'') (underFold_heq V c) (underFold_heq V c')).symm))

/-- The fold of `A` preserves identity cells. -/
theorem underFold_id (w : M.Word [Y] [V.dualObj A]) :
    Cell.post (Cell.tensL [A] (𝟙 w.eval : Cell w w)) (V.evWord A) = 𝟙 _ :=
  eq_of_heq ((underFold_heq V _).trans ((heq_of_eq (CategoryTheory.Functor.map_id _ w.eval)).trans
    (id_cell_heq rfl rfl (eval_underFold_heq V w)).symm))

/-- Unfolding a pair of right mates is natural in the second 1-morphism. -/
theorem unfoldPair_natural_dual {f : A ⟶ X} (α : P.dual f ⟶ P.dual f) :
    Cell.post (Cell.tensL [A] (Cell.post (V.rightMateCell α) (V.rightMateWord f)))
        (V.evWord A) ≫ V.unfoldPair f =
      V.unfoldPair f ≫ Cell.post (Cell.tensR (Cell.pre (letter₁ f)
        (letterCell (M := M) (a := [X]) (c := [A]) α)) [V.dualObj A]) (V.evWord A) := by
  let e := V.evWord A
  let ex := V.evWord X
  let l := letter₁ (M := M) f
  let R := V.rightMateWord f
  let R' := V.rightMateWord (P.dual f)
  let αk := letterCell (M := M) (a := [X]) (c := [A]) α
  let αR := V.rightMateCell α
  let σ := Cell.pre (R'.tensL [A]) (V.unfoldIso f).hom
  let σ' := Cell.pre (l.tensR [V.dualObj A]) (V.unfoldIso (P.dual f)).hom
  let S := Cell.post (slide l R') ex
  have h₁ : Cell.post (Cell.tensL [A] (Cell.post αR R)) e =
      Cell.post (αR.tensL [A]) ((R.tensL [A]).append e) :=
    (congrArg (fun c => Cell.post c e) (eq_of_heq (Cell.tens_post [A] [] αR R))).trans
      (eq_of_heq (Cell.post_post (αR.tensL [A]) (R.tensL [A]) e))
  have h₂ : Cell.post (αR.tensL [A]) ((R.tensL [A]).append e) ≫ σ =
      σ ≫ Cell.post (αR.tensL [A]) (V.bendWord f) :=
    Cell.exchange (αR.tensL [A]) (V.unfoldIso f).hom
  have h₃ : Cell.post (αR.tensL [A]) (V.bendWord f) ≫ S =
      S ≫ Cell.pre (l.tensR [V.dualObj A]) (Cell.post (αR.tensL [X]) ex) := by
    refine (congrArg (· ≫ S)
      (eq_of_heq (Cell.post_post (αR.tensL [A]) (l.tensR [V.dualObj X]) ex)).symm).trans ?_
    refine ((Cell.post_comp _ _ _).symm.trans ((congrArg (fun c => Cell.post c ex)
      (slide_natural_right l αR)).trans (Cell.post_comp _ _ _))).trans ?_
    exact congrArg (S ≫ ·) (eq_of_heq (Cell.pre_post (l.tensR [V.dualObj A]) (αR.tensL [X]) ex))
  have h₄ : Cell.pre (l.tensR [V.dualObj A]) (Cell.post (αR.tensL [X]) ex) ≫ σ' =
      σ' ≫ Cell.pre (l.tensR [V.dualObj A]) (V.bendCell α) :=
    (Cell.pre_comp _ _ _).symm.trans ((congrArg (Cell.pre (l.tensR [V.dualObj A]))
      (V.unfoldIso_natural α)).trans (Cell.pre_comp _ _ _))
  have h₅ : Cell.pre (l.tensR [V.dualObj A]) (V.bendCell α) =
      Cell.post (Cell.tensR (Cell.pre l αk) [V.dualObj A]) e :=
    (eq_of_heq (Cell.pre_post (l.tensR [V.dualObj A]) (αk.tensR [V.dualObj A]) e)).symm.trans
      (congrArg (fun c => Cell.post c e) (eq_of_heq (Cell.tens_pre [] [V.dualObj A] l αk)).symm)
  refine (congrArg (· ≫ V.unfoldPair f) h₁).trans ?_
  refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ S ≫ σ') h₂)).trans ?_
  refine (Category.assoc _ _ _).trans ((congrArg (σ ≫ ·) ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ σ') h₃).trans ((Category.assoc _ _ _).trans
      (congrArg (S ≫ ·) (h₄.trans (congrArg (σ' ≫ ·) h₅))))))).trans ?_)
  exact (congrArg (σ ≫ ·) (Category.assoc _ _ _).symm).trans (Category.assoc _ _ _).symm

/-- The counit of a pair of right mates: a cell that is the counit of the two letters once it is
unfolded. -/
theorem exists_mateCounit {f : A ⟶ X} {k : X ⟶ A} (h : P.dual f = k) (h' : P.dual k = f) :
    ∃ κ : Cell ((V.rightMateWord k).append (V.rightMateWord f)) (Word.nil [V.dualObj A]),
      Cell.post (V.mateUnit h) (V.rightMateWord f) ≫ Cell.pre (V.rightMateWord f) κ =
          𝟙 (V.rightMateWord f).eval ∧
        (∀ Θ : Cell (V.leftMateWord k) (V.rightMateWord k),
          V.mateUnit h = (V.isDual_rightMateWord h).unit ≫ Cell.pre (V.rightMateWord f) Θ →
            Cell.post Θ (V.rightMateWord f) ≫ κ = (V.isDual_rightMateWord h).counit) ∧
          ∀ α : k ⟶ k, Cell.post (Cell.tensL [A] (V.mateUnit h' ≫
            Cell.post (V.rightMateCell α) (V.rightMateWord f) ≫ κ)) (V.evWord A) =
              Cell.post (Cell.tensR ((isDual_letter (a := [A]) (c := [X]) f k h).unit ≫
                Cell.pre (letter₁ f) (letterCell (M := M) (a := [X]) (c := [A]) α) ≫
                  (isDual_letter (a := [A]) (c := [X]) f k h).symm.counit) [V.dualObj A])
                (V.evWord A) := by
  subst h
  let e := V.evWord A
  let R := V.rightMateWord f
  let R' := V.rightMateWord (P.dual f)
  let dl := isDual_letter (M := M) (P := P) (a := [A]) (c := [X]) f _ rfl
  let ε := Cell.post (dl.symm.counit.tensR [V.dualObj A]) e
  obtain ⟨κ, hκ⟩ := exists_underFold V (w := R'.append R) (w' := Word.nil [V.dualObj A])
    (V.unfoldPair f ≫ ε)
  refine ⟨κ, underFold_injective V ?_, fun Θ hΘ => underFold_injective V ?_, fun α => ?_⟩
  · refine (underFold_comp V (w := R) (w' := R.append (R'.append R)) (w'' := R)
      (Cell.post (V.mateUnit (g := f) rfl) R) (Cell.pre R κ)).trans (Eq.trans ?_
        ((V.mateUnit_counit f).trans (underFold_id V R).symm))
    refine congrArg (_ ≫ ·) (Eq.trans ?_ (congrArg (Cell.pre (R.tensL [A])) hκ))
    exact (congrArg (fun c => Cell.post c e) (eq_of_heq (Cell.tens_pre [A] [] R κ))).trans
      (eq_of_heq (Cell.pre_post (R.tensL [A]) (Cell.tensL [A] κ) e))
  · refine (underFold_comp V (w := (V.leftMateWord (P.dual f)).append R) (w' := R'.append R)
      (w'' := Word.nil [V.dualObj A]) (Cell.post Θ R) κ).trans ?_
    exact (congrArg (_ ≫ ·) hκ).trans (V.counit_unfold f hΘ)
  · let αR := V.rightMateCell α
    let αk := Cell.pre (letter₁ f) (letterCell (M := M) (a := [X]) (c := [A]) α)
    let ηl := Cell.post (dl.unit.tensR [V.dualObj A]) e
    let αl := Cell.post (Cell.tensR αk [V.dualObj A]) e
    let η := Cell.post (Cell.tensL [A] (V.mateUnit h')) e
    have hl : Cell.post (Cell.tensL [A] (V.mateUnit h' ≫ Cell.post αR R ≫ κ)) e =
        η ≫ Cell.post (Cell.tensL [A] (Cell.post αR R)) e ≫ V.unfoldPair f ≫ ε :=
      (underFold_comp V (w := Word.nil [V.dualObj A]) (w' := R'.append R)
        (w'' := Word.nil [V.dualObj A]) (V.mateUnit h') (Cell.post αR R ≫ κ)).trans
          (congrArg (η ≫ ·) ((underFold_comp V (w := R'.append R) (w' := R'.append R)
            (w'' := Word.nil [V.dualObj A]) (Cell.post αR R) κ).trans (congrArg (_ ≫ ·) hκ)))
    have hr : Cell.post (Cell.tensR (dl.unit ≫ αk ≫ dl.symm.counit) [V.dualObj A]) e =
        ηl ≫ αl ≫ ε :=
      (congrArg (fun c => Cell.post c e) ((Cell.tens_comp [] [V.dualObj A] dl.unit _).trans
        (congrArg (_ ≫ ·) (Cell.tens_comp [] [V.dualObj A] αk dl.symm.counit)))).trans
          ((Cell.post_comp _ _ _).trans (congrArg (ηl ≫ ·) (Cell.post_comp _ _ _)))
    refine hl.trans (Eq.trans ?_ hr.symm)
    refine (congrArg (η ≫ ·) ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ ε) (unfoldPair_natural_dual V α)).trans (Category.assoc _ _ _)))).trans ?_
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ αl ≫ ε) (V.mateUnit_unfoldPair f))

/-- The twist has a left inverse. -/
theorem twist_comp_eq_id {f : A ⟶ X}
    {Θ : Cell (V.leftMateWord (P.dual f)) (V.rightMateWord (P.dual f))}
    {κ : Cell ((V.rightMateWord (P.dual f)).append (V.rightMateWord f)) (Word.nil [V.dualObj A])}
    (hκ : Cell.post Θ (V.rightMateWord f) ≫ κ = (V.isDual_rightMateWord (f := f) rfl).counit) :
    Θ ≫ Cell.pre (V.rightMateWord (P.dual f)) (V.isDual_rightMateWord (f := f) rfl).unit ≫
        Cell.post κ (V.leftMateWord (P.dual f)) = 𝟙 (V.leftMateWord (P.dual f)).eval := by
  let R := V.rightMateWord f
  let R' := V.rightMateWord (P.dual f)
  let L' := V.leftMateWord (P.dual f)
  let d := V.isDual_rightMateWord (f := f) rfl
  have hz : Cell.pre L' d.unit ≫ Cell.post d.counit L' = 𝟙 L'.eval :=
    eq_of_heq ((comp_cell_heq rfl rfl HEq.rfl HEq.rfl HEq.rfl (Cell.cast_heq _ _ _).symm
      HEq.rfl).trans d.zigzag_right)
  have hx : Θ ≫ Cell.pre R' d.unit = Cell.pre L' d.unit ≫ Cell.post Θ (R.append L') :=
    (congrArg (· ≫ Cell.pre R' d.unit) (eq_of_heq (Cell.post_nil Θ)).symm).trans
      (Cell.exchange Θ d.unit)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ Cell.post κ L') hx).trans
    ((Category.assoc _ _ _).trans (Eq.trans (congrArg (Cell.pre L' d.unit ≫ ·) ?_) hz)))
  exact (congrArg (· ≫ Cell.post κ L') (eq_of_heq (Cell.post_post Θ R L')).symm).trans
    ((Cell.post_comp _ _ _).symm.trans (congrArg (fun c => Cell.post c L') hκ))

/-- The counit of the left mate is the twist followed by the counit of the pair of right mates. -/
theorem twist_comp_mateCounit {f : A ⟶ X}
    {Θ : Cell (V.leftMateWord (P.dual f)) (V.rightMateWord (P.dual f))}
    (hΘ : V.mateUnit (P.dual_dual f) = (V.isDual_rightMateWord (f := f) rfl).symm.unit ≫
      Cell.post Θ (V.rightMateWord f))
    {κ : Cell ((V.rightMateWord (P.dual f)).append (V.rightMateWord f)) (Word.nil [V.dualObj A])}
    (hκ : Cell.post Θ (V.rightMateWord f) ≫ κ = (V.isDual_rightMateWord (f := f) rfl).counit)
    {κ' : Cell ((V.rightMateWord f).append (V.rightMateWord (P.dual f))) (Word.nil [V.dualObj X])}
    (hκ' : Cell.post (V.mateUnit (P.dual_dual f)) (V.rightMateWord (P.dual f)) ≫
      Cell.pre (V.rightMateWord (P.dual f)) κ' = 𝟙 (V.rightMateWord (P.dual f)).eval) :
    Cell.pre (V.rightMateWord f) Θ ≫ κ' =
      (V.isDual_rightMateWord (f := f) rfl).symm.counit := by
  let R := V.rightMateWord f
  let R' := V.rightMateWord (P.dual f)
  let L' := V.leftMateWord (P.dual f)
  let d := (V.isDual_rightMateWord (f := f) rfl).symm
  let x : Cell (R.append L') (Word.nil [V.dualObj X]) := Cell.pre R Θ ≫ κ'
  let y : Cell L' L' := Cell.post d.unit L' ≫ Cell.pre L' x
  have hy : y ≫ Θ = Θ := by
    have ha : Cell.pre L' κ' ≫ Θ = Cell.post Θ (R.append R') ≫ Cell.pre R' κ' :=
      (congrArg (Cell.pre L' κ' ≫ ·) (eq_of_heq (Cell.post_nil Θ)).symm).trans
        (Cell.exchange Θ κ').symm
    have hb : Cell.pre L' (Cell.pre R Θ) ≫ Cell.post Θ (R.append R') =
        Cell.post Θ (R.append L') ≫ Cell.pre R' (Cell.pre R Θ) :=
      (Cell.exchange Θ (Cell.pre R Θ)).symm
    have hc : Cell.post d.unit L' ≫ Cell.post Θ (R.append L') =
        Cell.post (V.mateUnit (P.dual_dual f)) L' :=
      (congrArg (Cell.post d.unit L' ≫ ·) (eq_of_heq (Cell.post_post Θ R L')).symm).trans
        ((Cell.post_comp _ _ _).symm.trans (congrArg (fun c => Cell.post c L') hΘ.symm))
    have hd : Cell.post (V.mateUnit (P.dual_dual f)) L' ≫ Cell.pre R' (Cell.pre R Θ) =
        Θ ≫ Cell.post (V.mateUnit (P.dual_dual f)) R' :=
      (congrArg (_ ≫ ·) (eq_of_heq (Cell.pre_pre R' R Θ))).trans
        ((Cell.exchange (V.mateUnit (P.dual_dual f)) Θ).trans
          (congrArg (· ≫ _) (eq_of_heq (Cell.pre_nil Θ))))
    refine (congrArg (fun c => (Cell.post d.unit L' ≫ c) ≫ Θ) (Cell.pre_comp L' _ κ')).trans ?_
    refine ((Category.assoc _ _ _).trans (congrArg (Cell.post d.unit L' ≫ ·)
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ha).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hb).trans
          (Category.assoc _ _ _))))))).trans ?_
    refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hc)).trans ?_
    exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hd)).trans
      ((Category.assoc _ _ _).trans ((congrArg (Θ ≫ ·) hκ').trans (Category.comp_id Θ)))
  have hy' : y = 𝟙 L'.eval := by
    have h := twist_comp_eq_id V hκ
    refine (Category.comp_id y).symm.trans ((congrArg (y ≫ ·) h).symm.trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hy).trans h)))
  have hz : Cell.pre R d.unit ≫ Cell.post d.counit R = 𝟙 R.eval :=
    eq_of_heq ((comp_cell_heq rfl rfl HEq.rfl HEq.rfl HEq.rfl (Cell.cast_heq _ _ _).symm
      HEq.rfl).trans d.zigzag_right)
  have hx : Cell.post d.counit (R.append L') ≫ x = Cell.pre (R.append L') x ≫ d.counit :=
    ((congrArg (Cell.post d.counit (R.append L') ≫ ·) (eq_of_heq (Cell.pre_nil x)).symm).trans
      (Cell.exchange d.counit x)).trans
        (congrArg (Cell.pre (R.append L') x ≫ ·) (eq_of_heq (Cell.post_nil d.counit)))
  have h₁ : Cell.post (Cell.pre R d.unit) L' ≫ Cell.post d.counit (R.append L') = 𝟙 _ :=
    (congrArg (_ ≫ ·) (eq_of_heq (Cell.post_post d.counit R L')).symm).trans
      ((Cell.post_comp _ _ _).symm.trans ((congrArg (fun c => Cell.post c L') hz).trans
        (Cell.post_id R L')))
  have h₂ : Cell.post (Cell.pre R d.unit) L' ≫ Cell.pre (R.append L') x = 𝟙 _ :=
    (congrArg₂ (· ≫ ·) (eq_of_heq (Cell.pre_post R d.unit L'))
      (eq_of_heq (Cell.pre_pre R L' x)).symm).trans
        ((Cell.pre_comp _ _ _).symm.trans ((congrArg (Cell.pre R) hy').trans (Cell.pre_id R L')))
  refine (Category.id_comp x).symm.trans ((congrArg (· ≫ x) h₁).symm.trans
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hx).trans ?_)))
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ d.counit) h₂).trans
    (Category.id_comp d.counit))

/-- Under the fold of the target, the left planar trace of a right mate is the right planar
trace, both as composites of cells. -/
theorem rightMate_leftTrace_unfold {f : A ⟶ X} (α : f ⟶ f) :
    Cell.post (Cell.tensL [X] ((V.isDual_rightMateWord (f := f) rfl).unit ≫
        Cell.post (V.rightMateCell α) (V.leftMateWord (P.dual f)) ≫
          (V.isDual_rightMateWord (f := f) rfl).symm.counit)) (V.evWord X) =
      Cell.post (Cell.tensR ((isDual_letter (a := [A]) (c := [X]) f _ rfl).symm.unit ≫
          Cell.pre (letter₁ (P.dual f)) (letterCell (M := M) (a := [A]) (c := [X]) α) ≫
            (isDual_letter (a := [A]) (c := [X]) f _ rfl).counit) [V.dualObj X])
        (V.evWord X) := by
  obtain ⟨Θ, hΘ, hΘ'⟩ := V.exists_twists f
  obtain ⟨κ, -, hκ, -⟩ := exists_mateCounit V (f := f) rfl (P.dual_dual f)
  obtain ⟨κ', hκ', -, hα⟩ := exists_mateCounit V (P.dual_dual f) rfl
  let R := V.rightMateWord f
  let R' := V.rightMateWord (P.dual f)
  let L' := V.leftMateWord (P.dual f)
  let d := V.isDual_rightMateWord (f := f) rfl
  let αR := V.rightMateCell α
  refine Eq.trans (congrArg (fun c => Cell.post (Cell.tensL [X] c) (V.evWord X)) ?_) (hα α)
  have h₁ : Cell.pre R Θ ≫ κ' = d.symm.counit := twist_comp_mateCounit V hΘ' (hκ Θ hΘ) hκ'
  refine (congrArg (fun c => d.unit ≫ Cell.post αR L' ≫ c) h₁.symm).trans ?_
  refine (congrArg (d.unit ≫ ·) ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ κ') (Cell.exchange αR Θ)).trans (Category.assoc _ _ _)))).trans ?_
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hΘ.symm)

/-- The front 2-spherical trace of a 2-endomorphism of a 1-morphism into a dual object. -/
theorem frontTrace_eq_rightTrace_ev {g : Y ⟶ V.dualObj A} (β : g ⟶ g) :
    V.frontTrace β = P.rightTrace ((M.tensorLeft A).map β ▷ V.ev A) := by
  have hA := V.dualObj_dualObj A
  have he : HEq (V.evDual (V.dualObj A)) (V.ev A) :=
    (eqToHom_comp_hom_heq _ _).trans (congr_arg_heq V.ev hA)
  have ho : ∀ Z : B, M.tensorObj (V.dualObj (V.dualObj A)) Z = M.tensorObj A Z := fun Z => by
    rw [hA]
  exact eq_of_heq (rightTrace_heq P.toPlanarPivotal (ho _) rfl
    (comp_heq_comp (ho _) (ho _) rfl (M.tensorLeft_obj_congr hA rfl rfl HEq.rfl) he)
    (whiskerRight_cell_heq (ho _) (ho _) rfl (M.tensorLeft_obj_congr hA rfl rfl HEq.rfl)
      (M.tensorLeft_obj_congr hA rfl rfl HEq.rfl)
      (M.tensorLeft_map_congr hA rfl rfl HEq.rfl HEq.rfl HEq.rfl) he))

/-- The front 2-spherical trace of a right mate is the back 2-spherical trace. -/
theorem frontTrace_rightMateCell {f : A ⟶ X} (α : f ⟶ f) :
    V.frontTrace (A := V.dualObj X) (X := V.dualObj A) (V.rightMateCell α) = V.backTrace α := by
  let σ := V.unfoldIso f
  let c := Cell.post ((V.rightMateCell α).tensL [A]) (V.evWord A)
  have h₁ : V.backTrace α = P.rightTrace (V.bendCell α) :=
    eq_of_heq (rightTrace_heq P.toPlanarPivotal rfl rfl (heq_of_eq (V.eval_bendWord f).symm)
      (V.bendCell_heq α).symm)
  have h₂ : P.rightTrace c = P.rightTrace (V.bendCell α) := by
    refine (congrArg P.rightTrace ((Category.comp_id c).symm.trans
      ((congrArg (c ≫ ·) σ.hom_inv_id).symm.trans ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ σ.inv) (V.unfoldIso_natural α)))))).trans ?_
    refine (P.toPlanarPivotal.rightTrace_comp_comm (σ.hom ≫ V.bendCell α) σ.inv).trans
      (congrArg P.rightTrace ?_)
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ V.bendCell α) σ.inv_hom_id).trans
      (Category.id_comp _))
  refine (frontTrace_eq_rightTrace_ev V _).trans (Eq.trans ?_ (h₂.trans h₁.symm))
  exact eq_of_heq (rightTrace_heq P.toPlanarPivotal rfl rfl
    (eval_underFold_heq V (V.rightMateWord f)).symm (underFold_heq V (V.rightMateCell α)).symm)

/-- The front 2-spherical trace of the left planar trace of a right mate is the back 2-spherical
trace. -/
theorem frontTrace_leftTrace_rightMateCell {f : A ⟶ X} (α : f ⟶ f) :
    V.frontTrace (A := V.dualObj X) (X := V.dualObj X) (P.leftTrace (V.rightMateCell α)) =
      V.backTrace α := by
  let e := V.evWord X
  let d := V.isDual_rightMateWord (f := f) rfl
  let dl := isDual_letter (M := M) (P := P) (a := [A]) (c := [X]) f _ rfl
  let αl := letterCell (M := M) (a := [A]) (c := [X]) α
  let αR := V.rightMateCell α
  let tL := d.unit ≫ Cell.post αR (V.leftMateWord (P.dual f)) ≫ d.symm.counit
  let tR := dl.symm.unit ≫ Cell.pre (letter₁ (P.dual f)) αl ≫ dl.counit
  have hev := eval_letter (M := M) (a := [X, V.dualObj X]) (c := []) (V.ev X)
  have hf := eval_letter (M := M) (a := [A]) (c := [X]) f
  have h₁ : HEq ((M.tensorLeft X).map (P.leftTrace αR) ▷ V.ev X)
      (Cell.post (Cell.tensL [X] tL) e) := by
    refine HEq.trans ?_ (Cell.post_heq _ _).symm
    exact whiskerRight_cell_heq rfl rfl rfl (eval_tensL_heq [X] (Word.nil [V.dualObj X])).symm
      (eval_tensL_heq [X] (Word.nil [V.dualObj X])).symm
      ((M.tensorLeft_map_congr rfl rfl rfl HEq.rfl HEq.rfl (d.leftTrace_heq αR)).trans
        (Cell.tensL_heq [X] tL).symm) hev.symm
  have h₂ : HEq (Cell.post (Cell.tensR tR [V.dualObj X]) e)
      ((M.tensorRight (V.dualObj X)).map (P.rightTrace α) ▷ V.ev X) := by
    refine (Cell.post_heq _ _).trans ?_
    exact whiskerRight_cell_heq rfl rfl rfl (eval_tensR_heq (Word.nil [X]) [V.dualObj X])
      (eval_tensR_heq (Word.nil [X]) [V.dualObj X])
      ((Cell.tensR_heq tR [V.dualObj X]).trans (M.tensorRight_map_congr rfl rfl rfl HEq.rfl
        HEq.rfl ((dl.rightTrace_heq αl).symm.trans (rightTrace_heq P.toPlanarPivotal rfl rfl hf
          (letterCell_heq (M := M) (a := [A]) (c := [X]) α))))) hev
  refine (frontTrace_eq_rightTrace_ev V _).trans (Eq.trans ?_ (V.backTrace_rightTrace α))
  refine eq_of_heq (rightTrace_heq P.toPlanarPivotal rfl rfl ?_
    (h₁.trans ((heq_of_eq (rightMate_leftTrace_unfold V α)).trans h₂)))
  exact comp_heq_comp rfl rfl rfl ((heq_of_eq (M.tensorLeft_id X _)).trans
    (heq_of_eq (M.tensorRight_id _ X).symm)) HEq.rfl

/-- Four commutative squares in a row. -/
theorem comp_squares {C : Type*} [Category C] {o₀ o₁ o₂ o₃ o₄ : C} {a₀ : o₀ ⟶ o₀} {a₁ : o₁ ⟶ o₁}
    {a₂ : o₂ ⟶ o₂} {a₃ : o₃ ⟶ o₃} {a₄ : o₄ ⟶ o₄} {s : o₀ ⟶ o₁} {t : o₁ ⟶ o₂} {u : o₂ ⟶ o₃}
    {v : o₃ ⟶ o₄} (h₁ : a₀ ≫ s = s ≫ a₁) (h₂ : a₁ ≫ t = t ≫ a₂) (h₃ : a₂ ≫ u = u ≫ a₃)
    (h₄ : a₃ ≫ v = v ≫ a₄) : a₀ ≫ s ≫ t ≫ u ≫ v = (s ≫ t ≫ u ≫ v) ≫ a₄ := by
  simp only [Category.assoc]
  rw [← h₄, reassoc_of% h₁, reassoc_of% h₂, reassoc_of% h₃]

/-- Every 2-endomorphism of a 1-morphism between dual objects is the right mate of one, up to an
isomorphism of 1-morphisms. -/
theorem exists_rightMateCell {g : V.dualObj X ⟶ V.dualObj A} (β : g ⟶ g) :
    ∃ (f : A ⟶ X) (α : f ⟶ f) (ψ : (V.rightMateWord f).eval ≅ g),
      β = ψ.inv ≫ V.rightMateCell α ≫ ψ.hom := by
  let F : (V.dualObj X ⟶ V.dualObj A) ⥤ (M.tensorObj A (V.dualObj X) ⟶ M.tensorUnit) :=
    M.tensorLeft A ⋙ postcomp _ (V.ev A)
  let G : (A ⟶ X) ⥤ (M.tensorObj A (V.dualObj X) ⟶ M.tensorUnit) :=
    M.tensorRight (V.dualObj X) ⋙ postcomp _ (V.ev X)
  have hF : F.IsEquivalence := isEquivalence_tensorLeft_ev V (V.dualObj X) A
  have hG : G.IsEquivalence := V.isEquivalence_bend M A X
  let f := G.objPreimage (F.obj g)
  let φ : G.obj f ≅ F.obj g := G.objObjPreimageIso (F.obj g)
  let R : V.dualObj X ⟶ V.dualObj A := (V.rightMateWord f).eval
  let σ := V.unfoldIso f
  have e₁ : F.obj R = (((V.rightMateWord f).tensL [A]).append (V.evWord A)).eval :=
    eq_of_heq (eval_underFold_heq V (V.rightMateWord f)).symm
  have e₂ : (V.bendWord f).eval = G.obj f := V.eval_bendWord f
  let ψ₀ : F.obj R ≅ F.obj g := eqToIso e₁ ≪≫ σ ≪≫ eqToIso e₂ ≪≫ φ
  let ψ : R ≅ g := F.preimageIso ψ₀
  obtain ⟨α, hα⟩ := G.map_surjective (φ.hom ≫ F.map β ≫ φ.inv)
  refine ⟨f, α, ψ, ?_⟩
  let αR : R ⟶ R := V.rightMateCell α
  let U := Cell.post ((V.rightMateCell α).tensL [A]) (V.evWord A)
  have h₁ : F.map αR ≫ eqToHom e₁ = eqToHom e₁ ≫ U :=
    eq_of_heq ((comp_eqToHom_cell_heq _ _).trans ((underFold_heq V (V.rightMateCell α)).symm.trans
      (eqToHom_comp_cell_heq _ _).symm))
  have h₂ : V.bendCell α ≫ eqToHom e₂ = eqToHom e₂ ≫ G.map α :=
    eq_of_heq ((comp_eqToHom_cell_heq _ _).trans ((V.bendCell_heq α).trans
      (eqToHom_comp_cell_heq _ _).symm))
  have h₃ : G.map α ≫ φ.hom = φ.hom ≫ F.map β := by
    rw [hα, Category.assoc, Category.assoc, φ.inv_hom_id, Category.comp_id]
  have h₄ : U ≫ σ.hom = σ.hom ≫ V.bendCell α := V.unfoldIso_natural α
  have key : F.map αR ≫ ψ₀.hom = ψ₀.hom ≫ F.map β := comp_squares h₁ h₄ h₂ h₃
  have h : αR ≫ ψ.hom = ψ.hom ≫ β := F.map_injective (by
    rw [F.map_comp, F.map_comp]
    simpa only [ψ, Functor.preimageIso_hom, Functor.map_preimage] using key)
  exact ((congrArg (ψ.inv ≫ ·) h).trans ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ β) ψ.inv_hom_id).trans (Category.id_comp β)))).symm

/-- The front 2-spherical trace of the left planar trace of a 2-endomorphism is its front
2-spherical trace. -/
theorem frontTrace_leftTrace {f : A ⟶ X} (α : f ⟶ f) :
    V.frontTrace (P.leftTrace α) = V.frontTrace α := by
  have key : ∀ {C D Y Z : B} (_ : C = V.dualObj Y) (_ : D = V.dualObj Z) {g : C ⟶ D}
      (β : g ⟶ g), V.frontTrace (P.leftTrace β) = V.frontTrace β := by
    intro C D Y Z hC hD g β
    subst hC hD
    obtain ⟨f, α, ψ, rfl⟩ := exists_rightMateCell V β
    let αR : (V.rightMateWord f).eval ⟶ (V.rightMateWord f).eval := V.rightMateCell α
    have hc : (αR ≫ ψ.hom) ≫ ψ.inv = αR :=
      (Category.assoc _ _ _).trans ((congrArg (αR ≫ ·) ψ.hom_inv_id).trans (Category.comp_id αR))
    refine (congrArg V.frontTrace ((P.toPlanarPivotal.leftTrace_comp_comm ψ.inv
      (αR ≫ ψ.hom)).trans (congrArg P.leftTrace hc))).trans ?_
    refine (frontTrace_leftTrace_rightMateCell V α).trans ?_
    exact ((V.frontTrace_comp_comm ψ.inv (αR ≫ ψ.hom)).trans ((congrArg V.frontTrace hc).trans
      (frontTrace_rightMateCell V α))).symm
  exact key (V.dualObj_dualObj A).symm (V.dualObj_dualObj X).symm α

/-- The front 2-spherical trace of a 2-endomorphism `α` of `f : A ⟶ X` is the left planar trace
of `(A# ⊠ α) ∘ i_A`. -/
theorem frontTrace_eq_leftTrace {f : A ⟶ X} (α : f ⟶ f) :
    V.frontTrace α = P.leftTrace (V.coev A ◁ (M.tensorLeft (V.dualObj A)).map α) := by
  rw [leftTrace_whiskerLeft_tensorLeft P _ α (V.dual_coev A)]
  exact (frontTrace_leftTrace V α).symm

end Checks.CircularTraces
