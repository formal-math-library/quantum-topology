import Canon.Lemmas.Bicategory.Semistrict.SphericalTrace
import Canon.Lemmas.Bicategory.Semistrict.TraceComparison
import Canon.Lemmas.Bicategory.Semistrict.Word.TwistMate
import Canon.Lemmas.Bicategory.PlanarTraceCyclic

/-!
# The back trace and the left planar trace

The back 2-spherical trace of a 2-endomorphism of a 1-morphism is that of its left planar trace
(Douglas and Reutter, Proposition 2.2.9).  The bend of the 1-morphism is turned into its right
mate under the fold of the source, where the right planar trace of the mate becomes, by the two
twists, the left planar trace of the 1-morphism.

## Main results

* `Pivotal.backTrace_leftTrace`: the back trace of the left planar trace.
-/

noncomputable section

namespace CategoryTheory.Bicategory.SemistrictMonoidal.Pivotal

open Word

universe w v u

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B] {M : SemistrictMonoidal B}
  {P : M.PlanarPivotal} (V : Pivotal P) {A X : B}

/-- Two cancelling pairs in the middle of a composite. -/
theorem comp_cancel₂ {C : Type*} [Category C] {a b c e : C} {c' : a ⟶ b} {b' : b ⟶ c}
    {b₁ : c ⟶ b} {c₁ : b ⟶ a} {d : a ⟶ e} (h₁ : b' ≫ b₁ = 𝟙 b) (h₂ : c' ≫ c₁ = 𝟙 a) :
    c' ≫ b' ≫ (b₁ ≫ c₁) ≫ d = d := by
  rw [Category.assoc, ← Category.assoc b', h₁, Category.id_comp, ← Category.assoc, h₂,
    Category.id_comp]

/-- A composite of cells that contracts step by step to an identity. -/
theorem comp_chain {C : Type*} [Category C] {o₀ o₁ o₂ o₃ o₄ o₅ o₆ o₇ o₈ o₉ : C}
    {a : o₀ ⟶ o₁} {b : o₁ ⟶ o₂} {c : o₂ ⟶ o₃} {d : o₃ ⟶ o₄} {e : o₄ ⟶ o₀}
    {s : o₀ ⟶ o₅} {a₁ : o₅ ⟶ o₂} {a₂ : o₅ ⟶ o₆} {a₃ : o₆ ⟶ o₃} {a₄ : o₆ ⟶ o₇}
    {a₅ : o₇ ⟶ o₄} {n : o₅ ⟶ o₈} {i : o₈ ⟶ o₉} {w : o₉ ⟶ o₇} {x : o₉ ⟶ o₀}
    {y : o₈ ⟶ o₅} {z : o₅ ⟶ o₀} (h₁ : a ≫ b = s ≫ a₁) (h₂ : a₁ ≫ c = a₂ ≫ a₃)
    (h₃ : a₃ ≫ d = a₄ ≫ a₅) (h₄ : a₂ ≫ a₄ = n ≫ i ≫ w) (h₅ : w ≫ a₅ ≫ e = x)
    (h₆ : i ≫ x = y ≫ z) (h₇ : n ≫ y = 𝟙 o₅) (h₈ : s ≫ z = 𝟙 o₀) :
    a ≫ b ≫ c ≫ d ≫ e = 𝟙 o₀ := by
  rw [reassoc_of% h₁, reassoc_of% h₂, reassoc_of% h₃, reassoc_of% h₄, h₅, h₆, reassoc_of% h₇, h₈]

/-- The middle of a loop moves past a change of strands. -/
theorem comp_slide {C : Type*} [Category C] {o₀ o₁ o₂ o₃ o₄ : C} {u : o₀ ⟶ o₁} {a₁ : o₁ ⟶ o₁}
    {θ : o₁ ⟶ o₂} {a₂ : o₂ ⟶ o₂} {s : o₂ ⟶ o₃} {a₃ : o₃ ⟶ o₃} {c : o₃ ⟶ o₄} {v : o₀ ⟶ o₂}
    {n : o₀ ⟶ o₃} (h₁ : a₁ ≫ θ = θ ≫ a₂) (h₂ : u ≫ θ = v) (h₃ : a₂ ≫ s = s ≫ a₃)
    (h₄ : v ≫ s = n) : u ≫ a₁ ≫ θ ≫ s ≫ c = n ≫ a₃ ≫ c := by
  rw [reassoc_of% h₁, reassoc_of% h₂, reassoc_of% h₃, reassoc_of% h₄]

omit [Bicategory.Strict B] in
/-- Left planar traces of equal 2-endomorphisms. -/
theorem leftTrace_heq (Q : Bicategory.PlanarPivotal B) {a b a' b' : B} {f : a ⟶ b}
    {f' : a' ⟶ b'} (ha : a = a') (hb : b = b') (hf : HEq f f') {α : f ⟶ f} {α' : f' ⟶ f'}
    (hα : HEq α α') : HEq (Q.leftTrace α) (Q.leftTrace α') := by
  subst ha hb
  obtain rfl := eq_of_heq hf
  obtain rfl := eq_of_heq hα
  rfl

/-- Two right mates under the fold of the source, unfolded into the two letters. -/
def unfoldPair (f : A ⟶ X) :
    Cell (((V.rightMateWord (P.dual f)).tensL [A]).append
        (((V.rightMateWord f).tensL [A]).append (V.evWord A)))
      (((letter₁ f).tensR [V.dualObj A]).append (V.bendWord (P.dual f))) :=
  Cell.pre ((V.rightMateWord (P.dual f)).tensL [A]) (V.unfoldIso f).hom ≫
    Cell.post (slide (letter₁ f) (V.rightMateWord (P.dual f))) (V.evWord X) ≫
      Cell.pre ((letter₁ f).tensR [V.dualObj A]) (V.unfoldIso (P.dual f)).hom

/-- The interchangers of a right mate with the two letters cancel under the counit. -/
theorem unslide_pair_counit (f : A ⟶ X) :
    Cell.pre ((letter₁ f).tensR [V.dualObj X])
        (unslide (letter₁ (P.dual f)) (V.rightMateWord f)) ≫
      Cell.post (unslide (letter₁ f) (V.rightMateWord f))
          ((letter₁ (P.dual f)).tensR [V.dualObj A]) ≫
        Cell.pre ((V.rightMateWord f).tensL [A])
          ((isDual_letter (a := [A]) (c := [X]) f _ rfl).symm.counit.tensR [V.dualObj A]) =
      Cell.post ((isDual_letter (a := [A]) (c := [X]) f _ rfl).symm.counit.tensR [V.dualObj X])
        ((V.rightMateWord f).tensL [A]) := by
  let l := letter₁ (M := M) f
  let k := letter₁ (M := M) (P.dual f)
  let R := V.rightMateWord f
  let ε := (isDual_letter (M := M) (P := P) (a := [A]) (c := [X]) f _ rfl).symm.counit
  have hs : slide (l.append k) R = Cell.post (slide l R) (k.tensR [V.dualObj A]) ≫
      Cell.pre (l.tensR [V.dualObj X]) (slide k R) :=
    (eq_of_heq (slide_append_left l k R)).trans
      (congrArg (_ ≫ ·) (eq_of_heq (Cell.cast_heq _ _ _)))
  have hn : Cell.pre (R.tensL [A]) (ε.tensR [V.dualObj A]) =
      slide (l.append k) R ≫ Cell.post (ε.tensR [V.dualObj X]) (R.tensL [A]) :=
    ((Category.comp_id _).symm.trans (congrArg (_ ≫ ·)
      (eq_of_heq (slide_nil_left [A] R)).symm)).trans (slide_natural_left ε R)
  have h₁ : Cell.post (unslide l R) (k.tensR [V.dualObj A]) ≫
      Cell.post (slide l R) (k.tensR [V.dualObj A]) = 𝟙 _ :=
    (Cell.post_comp _ _ _).symm.trans ((congrArg (fun c => Cell.post c (k.tensR [V.dualObj A]))
      (slideIso l R).inv_hom_id).trans (Cell.post_id _ _))
  have h₂ : Cell.pre (l.tensR [V.dualObj X]) (unslide k R) ≫
      Cell.pre (l.tensR [V.dualObj X]) (slide k R) = 𝟙 _ :=
    (Cell.pre_comp _ _ _).symm.trans ((congrArg (Cell.pre (l.tensR [V.dualObj X]))
      (slideIso k R).inv_hom_id).trans (Cell.pre_id _ _))
  exact (congrArg (fun c => Cell.pre (l.tensR [V.dualObj X]) (unslide k R) ≫
    Cell.post (unslide l R) (k.tensR [V.dualObj A]) ≫ c)
      (hn.trans (congrArg (· ≫ Cell.post (ε.tensR [V.dualObj X]) (R.tensL [A])) hs))).trans
    (comp_cancel₂ h₁ h₂)

/-- The unit of a right mate, slid past the letter. -/
theorem mateUnit_slide (f : A ⟶ X) :
    Cell.post (Cell.tensL [A] (V.mateUnit (g := f) rfl)) ((letter₁ f).tensR [V.dualObj X]) ≫
      Cell.pre ((V.rightMateWord f).tensL [A])
        (slide (letter₁ f) (V.rightMateWord (P.dual f))) =
    Cell.pre ((letter₁ f).tensR [V.dualObj X]) (Cell.tensL [X] (V.mateUnit (g := f) rfl)) ≫
      Cell.post (unslide (letter₁ f) (V.rightMateWord f))
        ((V.rightMateWord (P.dual f)).tensL [X]) := by
  let l := letter₁ (M := M) f
  let R := V.rightMateWord f
  let R' := V.rightMateWord (P.dual f)
  let η := V.mateUnit (g := f) rfl
  have hn : Cell.post (η.tensL [A]) (l.tensR [V.dualObj X]) ≫ slide l (R.append R') =
      Cell.pre (l.tensR [V.dualObj X]) (η.tensL [X]) :=
    (slide_natural_right l η).trans ((congrArg (· ≫ _)
      (eq_of_heq (slide_nil_right l [V.dualObj X]))).trans (Category.id_comp _))
  have hs : slide l (R.append R') = Cell.pre (R.tensL [A]) (slide l R') ≫
      Cell.post (slide l R) (R'.tensL [X]) :=
    (eq_of_heq (slide_append_right l R R')).trans
      (congrArg (· ≫ _) (eq_of_heq (Cell.cast_heq _ _ _)))
  have hc : Cell.post (slide l R) (R'.tensL [X]) ≫ Cell.post (unslide l R) (R'.tensL [X]) = 𝟙 _ :=
    (Cell.post_comp _ _ _).symm.trans ((congrArg (fun c => Cell.post c (R'.tensL [X]))
      (slideIso l R).hom_inv_id).trans (Cell.post_id _ _))
  refine Eq.trans ?_ (congrArg (· ≫ Cell.post (unslide l R) (R'.tensL [X]))
    ((congrArg (Cell.post (η.tensL [A]) (l.tensR [V.dualObj X]) ≫ ·) hs).symm.trans hn))
  exact ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) hc).trans (Category.comp_id _))))).symm

/-- The unit of a right mate and the unfolded counit of the letters cancel. -/
theorem mateUnit_counit (f : A ⟶ X) :
    Cell.post (Cell.tensL [A] (Cell.post (V.mateUnit (g := f) rfl) (V.rightMateWord f)))
        (V.evWord A) ≫
      Cell.pre ((V.rightMateWord f).tensL [A]) (V.unfoldPair f ≫
        Cell.post ((isDual_letter (a := [A]) (c := [X]) f _ rfl).symm.counit.tensR [V.dualObj A])
          (V.evWord A)) = 𝟙 _ := by
  let e := V.evWord A
  let ex := V.evWord X
  let l := letter₁ (M := M) f
  let k := letter₁ (M := M) (P.dual f)
  let R := V.rightMateWord f
  let R' := V.rightMateWord (P.dual f)
  let T := V.bendWord f
  let RA := R.tensL [A]
  let fR := l.tensR [V.dualObj X]
  let η := V.mateUnit (g := f) rfl
  let d := isDual_letter (M := M) (P := P) (a := [A]) (c := [X]) f _ rfl
  let σ := V.unfoldIso f
  let σ' := (V.unfoldIso (P.dual f)).hom
  let εA := d.symm.counit.tensR [V.dualObj A]
  let εX := d.symm.counit.tensR [V.dualObj X]
  let N := Cell.pre fR (Cell.post (d.symm.unit.tensR [V.dualObj X]) ex)
  let τ := Cell.pre (fR.append (k.tensR [V.dualObj X])) σ.inv
  let U := Cell.post (unslide l R) ((k.tensR [V.dualObj A]).append e)
  let W := Cell.pre fR (Cell.post (unslide k R) e)
  let E := Cell.pre RA (Cell.post εA e)
  have hL : Cell.post (Cell.tensL [A] (Cell.post η R)) e =
      Cell.post (η.tensL [A]) (RA.append e) :=
    (congrArg (fun c => Cell.post c e) (eq_of_heq (Cell.tens_post [A] [] η R))).trans
      (eq_of_heq (Cell.post_post (η.tensL [A]) RA e))
  have h₁ : Cell.post (η.tensL [A]) (RA.append e) ≫
      Cell.pre RA (Cell.pre (R'.tensL [A]) σ.hom) = σ.hom ≫ Cell.post (η.tensL [A]) T :=
    ((congrArg (_ ≫ ·) (eq_of_heq (Cell.pre_pre RA (R'.tensL [A]) σ.hom))).trans
      (Cell.exchange (η.tensL [A]) σ.hom)).trans
        (congrArg (· ≫ _) (eq_of_heq (Cell.pre_nil σ.hom)))
  have h₂ : Cell.post (η.tensL [A]) T ≫ Cell.pre RA (Cell.post (slide l R') ex) =
      Cell.pre fR (Cell.post (η.tensL [X]) ex) ≫
        Cell.post (unslide l R) ((R'.tensL [X]).append ex) := by
    refine (congrArg₂ (· ≫ ·) (eq_of_heq (Cell.post_post (η.tensL [A]) fR ex)).symm
      (eq_of_heq (Cell.pre_post RA (slide l R') ex)).symm).trans ?_
    refine ((Cell.post_comp _ _ _).symm.trans ((congrArg (fun c => Cell.post c ex)
      (V.mateUnit_slide f)).trans (Cell.post_comp _ _ _))).trans ?_
    exact congrArg₂ (· ≫ ·) (eq_of_heq (Cell.pre_post fR (η.tensL [X]) ex))
      (eq_of_heq (Cell.post_post (unslide l R) (R'.tensL [X]) ex))
  have h₃ : Cell.post (unslide l R) ((R'.tensL [X]).append ex) ≫
      Cell.pre RA (Cell.pre (l.tensR [V.dualObj A]) σ') =
      Cell.pre fR (Cell.pre (R.tensL [X]) σ') ≫ U :=
    ((congrArg (_ ≫ ·) (eq_of_heq (Cell.pre_pre RA (l.tensR [V.dualObj A]) σ'))).trans
      (Cell.exchange (unslide l R) σ')).trans
        (congrArg (· ≫ U) (eq_of_heq (Cell.pre_pre fR (R.tensL [X]) σ')).symm)
  have h₄ : Cell.pre fR (Cell.post (η.tensL [X]) ex) ≫
      Cell.pre fR (Cell.pre (R.tensL [X]) σ') = N ≫ τ ≫ W :=
    (Cell.pre_comp _ _ _).symm.trans ((congrArg (Cell.pre fR) (V.mateUnit_unfold rfl)).trans
      ((Cell.pre_comp _ _ _).trans (congrArg (N ≫ ·) ((Cell.pre_comp _ _ _).trans
        (congrArg (· ≫ W) (eq_of_heq (Cell.pre_pre fR (k.tensR [V.dualObj X]) σ.inv)))))))
  have h₅ : W ≫ U ≫ E = Cell.post εX (RA.append e) := by
    refine (congrArg₂ (· ≫ ·) (eq_of_heq (Cell.pre_post fR (unslide k R) e)).symm
      (congrArg₂ (· ≫ ·) (eq_of_heq (Cell.post_post (unslide l R) (k.tensR [V.dualObj A]) e)).symm
        (eq_of_heq (Cell.pre_post RA εA e)).symm)).trans ?_
    refine ((congrArg (_ ≫ ·) (Cell.post_comp _ _ _).symm).trans
      (Cell.post_comp _ _ _).symm).trans ?_
    exact (congrArg (fun c => Cell.post c e) (V.unslide_pair_counit f)).trans
      (eq_of_heq (Cell.post_post εX RA e))
  have h₆ : τ ≫ Cell.post εX (RA.append e) = Cell.post εX T ≫ σ.inv :=
    (Cell.exchange εX σ.inv).symm.trans
      (congrArg (Cell.post εX T ≫ ·) (eq_of_heq (Cell.pre_nil σ.inv)))
  have h₇ : N ≫ Cell.post εX T = 𝟙 T.eval := by
    have hz : Cell.pre l d.symm.unit ≫ Cell.post d.symm.counit l = 𝟙 l.eval :=
      eq_of_heq ((comp_cell_heq rfl rfl HEq.rfl HEq.rfl HEq.rfl (Cell.cast_heq _ _ _).symm
        HEq.rfl).trans d.symm.zigzag_right)
    refine (congrArg₂ (· ≫ ·) (eq_of_heq (Cell.pre_post fR
      (d.symm.unit.tensR [V.dualObj X]) ex)).symm
        (eq_of_heq (Cell.post_post εX fR ex)).symm).trans ?_
    refine (Cell.post_comp _ _ _).symm.trans ((congrArg (fun c => Cell.post c ex) ?_).trans
      (Cell.post_id _ _))
    exact (congrArg₂ (· ≫ ·) (eq_of_heq (Cell.tens_pre [] [V.dualObj X] l d.symm.unit)).symm
      (eq_of_heq (Cell.tens_post [] [V.dualObj X] d.symm.counit l)).symm).trans
        ((Cell.tens_comp _ _ _ _).symm.trans ((congrArg (Cell.tens [] [V.dualObj X]) hz).trans
          (Cell.tens_id _ _ _)))
  have hP : Cell.pre RA (V.unfoldPair f ≫ Cell.post εA e) =
      Cell.pre RA (Cell.pre (R'.tensL [A]) σ.hom) ≫ Cell.pre RA (Cell.post (slide l R') ex) ≫
        Cell.pre RA (Cell.pre (l.tensR [V.dualObj A]) σ') ≫ E :=
    (Cell.pre_comp _ _ _).trans ((congrArg (· ≫ E) ((Cell.pre_comp _ _ _).trans
      (congrArg (_ ≫ ·) (Cell.pre_comp _ _ _)))).trans
        ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))))
  refine (congrArg₂ (· ≫ ·) hL hP).trans ?_
  exact comp_chain h₁ h₂ h₃ h₄ h₅ h₆ h₇ σ.hom_inv_id

/-- The counit of a right mate, under the fold, is the unfolded counit of the letters after the
twist. -/
theorem counit_unfold (f : A ⟶ X)
    {Θ : Cell (V.leftMateWord (P.dual f)) (V.rightMateWord (P.dual f))}
    (hΘ : V.mateUnit (g := f) rfl = (V.isDual_rightMateWord (f := f) rfl).unit ≫
      Cell.pre (V.rightMateWord f) Θ) :
    Cell.post (Cell.tensL [A] (Cell.post Θ (V.rightMateWord f))) (V.evWord A) ≫
      V.unfoldPair f ≫
        Cell.post ((isDual_letter (a := [A]) (c := [X]) f _ rfl).symm.counit.tensR [V.dualObj A])
          (V.evWord A) =
      Cell.post (Cell.tensL [A] (V.isDual_rightMateWord (f := f) rfl).counit) (V.evWord A) := by
  let e := V.evWord A
  let R := V.rightMateWord f
  let L' := V.leftMateWord (P.dual f)
  let d := V.isDual_rightMateWord (f := f) rfl
  let RA := R.tensL [A]
  let Φ := Cell.post (Cell.tensL [A] (Cell.post Θ R)) e ≫ V.unfoldPair f ≫
    Cell.post ((isDual_letter (a := [A]) (c := [X]) f _ rfl).symm.counit.tensR [V.dualObj A]) e
  let εA := Cell.post (Cell.tensL [A] d.counit) e
  have hz : Cell.pre L' d.unit ≫ Cell.post d.counit L' = 𝟙 L'.eval :=
    eq_of_heq ((comp_cell_heq rfl rfl HEq.rfl HEq.rfl HEq.rfl (Cell.cast_heq _ _ _).symm
      HEq.rfl).trans d.zigzag_right)
  let Z₁ := Cell.pre (L'.tensL [A]) (Cell.post (Cell.tensL [A] (Cell.post d.unit R)) e)
  let Z₂ := Cell.post (Cell.tensL [A] d.counit)
    ((L'.tensL [A]).append (RA.append e))
  have hk : Cell.post (Cell.tensL [A] (Cell.post d.unit R)) e ≫ Cell.pre RA Φ = 𝟙 _ := by
    have hΦ : Cell.pre RA (Cell.post (Cell.tensL [A] (Cell.post Θ R)) e) =
        Cell.post (Cell.tensL [A] (Cell.post (Cell.pre R Θ) R)) e :=
      (eq_of_heq (Cell.pre_post RA (Cell.tensL [A] (Cell.post Θ R)) e)).symm.trans
        (congrArg (fun c => Cell.post c e)
        ((eq_of_heq (Cell.tens_pre [A] [] R (Cell.post Θ R))).symm.trans
          (congrArg (Cell.tensL [A]) (eq_of_heq (Cell.pre_post R Θ R)).symm)))
    let Ψ := V.unfoldPair f ≫
      Cell.post ((isDual_letter (a := [A]) (c := [X]) f _ rfl).symm.counit.tensR [V.dualObj A]) e
    have hΦ' : Cell.pre RA Φ =
        Cell.post (Cell.tensL [A] (Cell.post (Cell.pre R Θ) R)) e ≫ Cell.pre RA Ψ :=
      (Cell.pre_comp RA (Cell.post (Cell.tensL [A] (Cell.post Θ R)) e) Ψ).trans
        (congrArg (· ≫ Cell.pre RA Ψ) hΦ)
    refine (congrArg (Cell.post (Cell.tensL [A] (Cell.post d.unit R)) e ≫ ·) hΦ').trans ?_
    refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)).trans (V.mateUnit_counit f)
    exact (Cell.post_comp _ _ _).symm.trans (congrArg (fun c => Cell.post c e)
      ((Cell.tens_comp _ _ _ _).symm.trans (congrArg (Cell.tensL [A])
        ((Cell.post_comp _ _ _).symm.trans (congrArg (fun c => Cell.post c R) hΘ.symm)))))
  have hi : Z₁ ≫ Z₂ = 𝟙 _ := by
    have h₁ : Z₁ = Cell.post (Cell.tensL [A] (Cell.post (Cell.pre L' d.unit) R)) e :=
      (eq_of_heq (Cell.pre_post (L'.tensL [A])
        (Cell.tensL [A] (Cell.post d.unit R)) e)).symm.trans (congrArg (fun c => Cell.post c e)
        ((eq_of_heq (Cell.tens_pre [A] [] L' (Cell.post d.unit R))).symm.trans
          (congrArg (Cell.tensL [A]) (eq_of_heq (Cell.pre_post L' d.unit R)).symm)))
    have h₂ : Z₂ = Cell.post (Cell.tensL [A] (Cell.post (Cell.post d.counit L') R)) e :=
      ((congrArg (fun c => Cell.post c e) ((congrArg (Cell.tensL [A])
        (eq_of_heq (Cell.post_post d.counit L' R))).trans
          (eq_of_heq (Cell.tens_post [A] [] d.counit (L'.append R))))).trans
            (eq_of_heq (Cell.post_post (Cell.tensL [A] d.counit)
              ((L'.append R).tensL [A]) e))).symm
    refine (congrArg₂ (· ≫ ·) h₁ h₂).trans ((Cell.post_comp _ _ _).symm.trans ?_)
    refine (congrArg (fun c => Cell.post c e) ((Cell.tens_comp _ _ _ _).symm.trans
      (congrArg (Cell.tensL [A]) ((Cell.post_comp _ _ _).symm.trans
        ((congrArg (fun c => Cell.post c R) hz).trans (Cell.post_id _ _)))))).trans ?_
    exact (congrArg (fun c => Cell.post c e) (Cell.tens_id [A] [] (L'.append R))).trans
      (Cell.post_id _ _)
  have hx : Z₂ ≫ Φ = Cell.pre (((L'.append R)).tensL [A]) Φ ≫ εA :=
    ((congrArg (Z₂ ≫ ·) (eq_of_heq (Cell.pre_nil Φ)).symm).trans
      (Cell.exchange (Cell.tensL [A] d.counit) Φ))
  refine (Category.id_comp Φ).symm.trans ?_
  refine ((congrArg (· ≫ Φ) hi).symm.trans ((Category.assoc _ _ _).trans
    ((congrArg (Z₁ ≫ ·) hx).trans (Category.assoc _ _ _).symm))).trans ?_
  refine (congrArg (· ≫ εA) ?_).trans (Category.id_comp εA)
  exact (congrArg (Z₁ ≫ ·) (eq_of_heq (Cell.pre_pre (L'.tensL [A]) RA Φ)).symm).trans
    ((Cell.pre_comp _ _ _).symm.trans ((congrArg (Cell.pre (L'.tensL [A])) hk).trans
      (Cell.pre_id _ _)))

/-- Unfolding a pair of right mates is natural in the first 1-morphism. -/
theorem unfoldPair_natural {f : A ⟶ X} (α : f ⟶ f) :
    Cell.post (Cell.tensL [A]
        (Cell.pre (V.rightMateWord (P.dual f)) (V.rightMateCell α))) (V.evWord A) ≫
      V.unfoldPair f =
    V.unfoldPair f ≫ Cell.post (Cell.tensR (Cell.post (letterCell (M := M) (a := [A]) (c := [X]) α)
      (letter₁ (P.dual f))) [V.dualObj A]) (V.evWord A) := by
  let e := V.evWord A
  let ex := V.evWord X
  let l := letter₁ (M := M) f
  let R' := V.rightMateWord (P.dual f)
  let αl := letterCell (M := M) (a := [A]) (c := [X]) α
  let αR := V.rightMateCell α
  let σ := (V.unfoldIso f).hom
  let σ' := Cell.pre (l.tensR [V.dualObj A]) (V.unfoldIso (P.dual f)).hom
  let S := Cell.post (slide l R') ex
  have h₁ : Cell.post (Cell.tensL [A] (Cell.pre R' αR)) e =
      Cell.pre (R'.tensL [A]) (Cell.post (αR.tensL [A]) e) :=
    (congrArg (fun c => Cell.post c e) (eq_of_heq (Cell.tens_pre [A] [] R' αR))).trans
      (eq_of_heq (Cell.pre_post (R'.tensL [A]) (αR.tensL [A]) e))
  have h₂ : Cell.pre (R'.tensL [A]) (Cell.post (αR.tensL [A]) e) ≫ Cell.pre (R'.tensL [A]) σ =
      Cell.pre (R'.tensL [A]) σ ≫ Cell.pre (R'.tensL [A]) (V.bendCell α) :=
    (Cell.pre_comp _ _ _).symm.trans ((congrArg (Cell.pre (R'.tensL [A]))
      (V.unfoldIso_natural α)).trans (Cell.pre_comp _ _ _))
  have h₃ : Cell.pre (R'.tensL [A]) (V.bendCell α) ≫ S =
      S ≫ Cell.post (αl.tensR [V.dualObj A]) ((R'.tensL [X]).append ex) := by
    refine (congrArg (· ≫ S)
      (eq_of_heq (Cell.pre_post (R'.tensL [A]) (αl.tensR [V.dualObj X]) ex)).symm).trans ?_
    refine ((Cell.post_comp _ _ _).symm.trans ((congrArg (fun c => Cell.post c ex)
      (slide_natural_left αl R')).trans (Cell.post_comp _ _ _))).trans ?_
    exact congrArg (S ≫ ·) (eq_of_heq (Cell.post_post _ (R'.tensL [X]) ex))
  have h₄ : Cell.post (αl.tensR [V.dualObj A]) ((R'.tensL [X]).append ex) ≫ σ' =
      σ' ≫ Cell.post (Cell.tensR (Cell.post αl (letter₁ (P.dual f))) [V.dualObj A]) e := by
    refine (Cell.exchange (αl.tensR [V.dualObj A]) (V.unfoldIso (P.dual f)).hom).trans
      (congrArg (σ' ≫ ·) ?_)
    exact ((congrArg (fun c => Cell.post c e)
      (eq_of_heq (Cell.tens_post [] [V.dualObj A] αl (letter₁ (P.dual f))))).trans
        (eq_of_heq (Cell.post_post (αl.tensR [V.dualObj A])
          ((letter₁ (P.dual f)).tensR [V.dualObj A]) e))).symm
  refine (congrArg (· ≫ V.unfoldPair f) h₁).trans ?_
  refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ S ≫ σ') h₂)).trans ?_
  refine (Category.assoc _ _ _).trans
    ((congrArg (Cell.pre (R'.tensL [A]) σ ≫ ·) ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ σ') h₃).trans ((Category.assoc _ _ _).trans
        (congrArg (S ≫ ·) h₄))))).trans ?_)
  exact (congrArg (Cell.pre (R'.tensL [A]) σ ≫ ·) (Category.assoc _ _ _).symm).trans
    (Category.assoc _ _ _).symm

/-- The unit of a pair of right mates, unfolded, is the unit of the letters. -/
theorem mateUnit_unfoldPair (f : A ⟶ X) :
    Cell.post (Cell.tensL [A] (V.mateUnit (P.dual_dual f))) (V.evWord A) ≫ V.unfoldPair f =
      Cell.post ((isDual_letter (a := [A]) (c := [X]) f _ rfl).unit.tensR [V.dualObj A])
        (V.evWord A) := by
  let e := V.evWord A
  let ex := V.evWord X
  let l := letter₁ (M := M) f
  let R' := V.rightMateWord (P.dual f)
  let σi := Cell.pre (l.tensR [V.dualObj A]) (V.unfoldIso (P.dual f)).inv
  let σ' := Cell.pre (l.tensR [V.dualObj A]) (V.unfoldIso (P.dual f)).hom
  let S := Cell.post (slide l R') ex
  let Si := Cell.post (unslide l R') ex
  let η := Cell.post ((isDual_letter (M := M) (P := P) (a := [A]) (c := [X]) f _
    rfl).unit.tensR [V.dualObj A]) e
  have hS : Si ≫ S = 𝟙 _ :=
    (Cell.post_comp _ _ _).symm.trans ((congrArg (fun c => Cell.post c ex)
      (slideIso l R').inv_hom_id).trans (Cell.post_id _ _))
  have hσ : σi ≫ σ' = 𝟙 _ :=
    (Cell.pre_comp _ _ _).symm.trans ((congrArg (Cell.pre (l.tensR [V.dualObj A]))
      (V.unfoldIso (P.dual f)).inv_hom_id).trans (Cell.pre_id _ _))
  refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ S ≫ σ')
    (V.mateUnit_unfold (P.dual_dual f)))).trans ?_
  refine (Category.assoc _ _ _).trans ((congrArg (η ≫ ·) ?_).trans (Category.comp_id η))
  exact (Category.assoc _ _ _).trans ((congrArg (σi ≫ ·) ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ σ') hS).trans (Category.id_comp σ')))).trans hσ)

/-- Under the fold of the source, the right planar trace of a right mate is the left planar
trace, both as composites of cells. -/
theorem rightMate_trace_unfold {f : A ⟶ X} (α : f ⟶ f) :
    Cell.post (Cell.tensL [A] ((V.isDual_rightMateWord (f := f) rfl).symm.unit ≫
        Cell.pre (V.leftMateWord (P.dual f)) (V.rightMateCell α) ≫
          (V.isDual_rightMateWord (f := f) rfl).counit)) (V.evWord A) =
      Cell.post (Cell.tensR ((isDual_letter (a := [A]) (c := [X]) f _ rfl).unit ≫
          Cell.post (letterCell (M := M) (a := [A]) (c := [X]) α) (letter₁ (P.dual f)) ≫
            (isDual_letter (a := [A]) (c := [X]) f _ rfl).symm.counit) [V.dualObj A])
        (V.evWord A) := by
  obtain ⟨Θ, hΘ, hΘ'⟩ := V.exists_twists f
  let e := V.evWord A
  let R := V.rightMateWord f
  let R' := V.rightMateWord (P.dual f)
  let L' := V.leftMateWord (P.dual f)
  let d := V.isDual_rightMateWord (f := f) rfl
  let dl := isDual_letter (M := M) (P := P) (a := [A]) (c := [X]) f _ rfl
  let αl := letterCell (M := M) (a := [A]) (c := [X]) α
  let αR := V.rightMateCell α
  let U := Cell.post (Cell.tensL [A] d.symm.unit) e
  let A₁ := Cell.post (Cell.tensL [A] (Cell.pre L' αR)) e
  let A₂ := Cell.post (Cell.tensL [A] (Cell.pre R' αR)) e
  let Θ₁ := Cell.post (Cell.tensL [A] (Cell.post Θ R)) e
  let S := V.unfoldPair f
  let η := Cell.post (dl.unit.tensR [V.dualObj A]) e
  let αk := Cell.post (Cell.tensR (Cell.post αl (letter₁ (P.dual f))) [V.dualObj A]) e
  let ε := Cell.post (dl.symm.counit.tensR [V.dualObj A]) e
  have h₁ : A₁ ≫ Θ₁ = Θ₁ ≫ A₂ := by
    refine (Cell.post_comp _ _ _).symm.trans ((congrArg (fun c => Cell.post c e) ?_).trans
      (Cell.post_comp _ _ _))
    exact (Cell.tens_comp _ _ _ _).symm.trans ((congrArg (Cell.tensL [A])
      (Cell.exchange Θ αR).symm).trans (Cell.tens_comp _ _ _ _))
  have h₂ : U ≫ Θ₁ = Cell.post (Cell.tensL [A] (V.mateUnit (P.dual_dual f))) e :=
    (Cell.post_comp _ _ _).symm.trans (congrArg (fun c => Cell.post c e)
      ((Cell.tens_comp _ _ _ _).symm.trans (congrArg (Cell.tensL [A]) hΘ'.symm)))
  have hl : Cell.post (Cell.tensL [A] (d.symm.unit ≫ Cell.pre L' αR ≫ d.counit)) e =
      U ≫ A₁ ≫ Cell.post (Cell.tensL [A] d.counit) e :=
    (congrArg (fun c => Cell.post c e) ((Cell.tens_comp [A] [] d.symm.unit _).trans
      (congrArg (_ ≫ ·) (Cell.tens_comp [A] [] (Cell.pre L' αR) d.counit)))).trans
        ((Cell.post_comp _ _ _).trans (congrArg (U ≫ ·) (Cell.post_comp _ _ _)))
  have hr : Cell.post (Cell.tensR (dl.unit ≫ Cell.post αl (letter₁ (P.dual f)) ≫ dl.symm.counit)
      [V.dualObj A]) e = η ≫ αk ≫ ε :=
    (congrArg (fun c => Cell.post c e) ((Cell.tens_comp [] [V.dualObj A] dl.unit _).trans
      (congrArg (_ ≫ ·) (Cell.tens_comp [] [V.dualObj A] _ dl.symm.counit)))).trans
        ((Cell.post_comp _ _ _).trans (congrArg (η ≫ ·) (Cell.post_comp _ _ _)))
  refine (hl.trans (congrArg (fun c => U ≫ A₁ ≫ c) (V.counit_unfold f hΘ).symm)).trans
    (Eq.trans ?_ hr.symm)
  exact comp_slide h₁ h₂ (V.unfoldPair_natural α) (V.mateUnit_unfoldPair f)

/-- The back 2-spherical trace of the left planar trace of a 2-endomorphism is its back
2-spherical trace. -/
theorem backTrace_leftTrace {f : A ⟶ X} (α : f ⟶ f) :
    V.backTrace (P.leftTrace α) = V.backTrace α := by
  let e := V.evWord A
  let R := V.rightMateWord f
  let d := V.isDual_rightMateWord (f := f) rfl
  let dl := isDual_letter (M := M) (P := P) (a := [A]) (c := [X]) f _ rfl
  let αl := letterCell (M := M) (a := [A]) (c := [X]) α
  let αR := V.rightMateCell α
  let σ := V.unfoldIso f
  let c := Cell.post (αR.tensL [A]) e
  let tR := d.symm.unit ≫ Cell.pre (V.leftMateWord (P.dual f)) αR ≫ d.counit
  let tL := dl.unit ≫ Cell.post αl (letter₁ (P.dual f)) ≫ dl.symm.counit
  have hev := eval_letter (M := M) (a := [A, V.dualObj A]) (c := []) (V.ev A)
  have hf := eval_letter (M := M) (a := [A]) (c := [X]) f
  have h₁ : V.backTrace α = P.rightTrace (V.bendCell α) :=
    eq_of_heq (rightTrace_heq P.toPlanarPivotal rfl rfl (heq_of_eq (V.eval_bendWord f).symm)
      (V.bendCell_heq α).symm)
  have h₂ : P.rightTrace (V.bendCell α) = P.rightTrace c := by
    have hb : V.bendCell α = σ.inv ≫ c ≫ σ.hom :=
      ((congrArg (σ.inv ≫ ·) (V.unfoldIso_natural α)).trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ V.bendCell α) σ.inv_hom_id).trans (Category.id_comp _)))).symm
    refine (congrArg P.rightTrace hb).trans
      ((P.toPlanarPivotal.rightTrace_comp_comm σ.inv (c ≫ σ.hom)).trans (congrArg P.rightTrace ?_))
    exact (Category.assoc _ _ _).trans ((congrArg (c ≫ ·) σ.hom_inv_id).trans
      (Category.comp_id c))
  have h₃ : P.rightTrace c =
      P.rightTrace ((M.tensorLeft A).map (P.rightTrace αR) ▷ V.ev A) := by
    refine (eq_of_heq (rightTrace_heq P.toPlanarPivotal rfl rfl
      ((heq_of_eq (eval_append _ _)).trans (comp_heq_comp rfl rfl rfl (eval_tensL_heq [A] R) hev))
      ((Cell.post_heq _ _).trans (whiskerRight_cell_heq rfl rfl rfl (eval_tensL_heq [A] R)
        (eval_tensL_heq [A] R) (Cell.tensL_heq [A] αR) hev)))).trans ?_
    exact (P.rightTrace_tensorLeft_whiskerRight A αR (V.ev A)).symm
  have h₄ : HEq ((M.tensorLeft A).map (P.rightTrace αR) ▷ V.ev A)
      (Cell.post (Cell.tensL [A] tR) e) := by
    refine HEq.trans ?_ (Cell.post_heq _ _).symm
    exact whiskerRight_cell_heq rfl rfl rfl (eval_tensL_heq [A] (Word.nil [V.dualObj A])).symm
      (eval_tensL_heq [A] (Word.nil [V.dualObj A])).symm
      ((M.tensorLeft_map_congr rfl rfl rfl HEq.rfl HEq.rfl (d.rightTrace_heq αR)).trans
        (Cell.tensL_heq [A] tR).symm) hev.symm
  have h₅ : HEq (Cell.post (Cell.tensR tL [V.dualObj A]) e)
      ((M.tensorRight (V.dualObj A)).map (P.leftTrace α) ▷ V.ev A) := by
    refine (Cell.post_heq _ _).trans ?_
    exact whiskerRight_cell_heq rfl rfl rfl (eval_tensR_heq (Word.nil [A]) [V.dualObj A])
      (eval_tensR_heq (Word.nil [A]) [V.dualObj A])
      ((Cell.tensR_heq tL [V.dualObj A]).trans (M.tensorRight_map_congr rfl rfl rfl HEq.rfl
        HEq.rfl ((dl.leftTrace_heq αl).symm.trans (leftTrace_heq P.toPlanarPivotal rfl rfl hf
          (letterCell_heq (M := M) (a := [A]) (c := [X]) α))))) hev
  refine ((h₁.trans h₂).trans (h₃.trans ?_)).symm
  refine eq_of_heq (rightTrace_heq P.toPlanarPivotal rfl rfl ?_
    (h₄.trans ((heq_of_eq (V.rightMate_trace_unfold α)).trans h₅)))
  exact comp_heq_comp rfl rfl rfl ((heq_of_eq (M.tensorLeft_id A _)).trans
    (heq_of_eq (M.tensorRight_id _ A).symm)) HEq.rfl

end CategoryTheory.Bicategory.SemistrictMonoidal.Pivotal
