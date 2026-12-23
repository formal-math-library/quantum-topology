/-
Tests for the 2-category `U` of Khovanov and Lauda.
-/
import Canon.KacMoody.KhovanovLaudaTwoCategory
import Canon.KacMoody.KhovanovLaudaRelations.Sanity
import Canon.CategoryTheory.Bicategory.Linear.Completion.Sanity
import Canon.Lemmas.KacMoody.FixedPoint.Torsion
import Canon.Lemmas.KacMoody.StandardRepU

/-!
# Tests for the 2-category `U` of Khovanov and Lauda

The weight `λ` as an object of `U` is `KacMoody.KhovanovLaudaTwoCategory.obj`, the 1-morphism
`E_x 1_λ{t}` of a signed sequence `x` with shift `t` is
`KacMoody.KhovanovLaudaTwoCategory.ofSequence`, and the 2-morphism given by a homogeneous
combination of diagrams is `KacMoody.KhovanovLaudaTwoCategory.ofDiagram`.

* Objects and 1-morphisms: the objects are the weights; `E_x 1_λ{t}` determines `x` and `t`; the
  identity 1-morphism is `1_λ{0}`; composition concatenates the sequences and adds the shifts;
  every 1-morphism is a finite direct sum of 1-morphisms `E_x 1_λ{t}`.
* 2-morphisms: those from `E_x 1_λ{t}` to `E_y 1_λ{t'}` are the classes of the combinations of
  diagrams of degree `t - t'`, two combinations giving the same class exactly when they differ
  by the relations of Khovanov and Lauda; the classes are the homogeneous 2-morphisms of the
  strict 2-category `KacMoody.U` for the matrix of the Cartan datum and bubble parameters one;
  they are composed by stacking diagrams; whiskering by `E_z 1_λ{s}` writes the strands of `z`
  beside the diagrams and keeps the degree, and horizontal composition is `k`-bilinear.
* Direct sums: the 2-morphisms between direct sums are the matrices of 2-morphisms between the
  summands.
* Generators and degrees: the words between which the generating diagrams go; a dot has degree
  `i · i`, a crossing `-(i · j)`, the cups and caps `c_{±i,λ}`; a dot is not of degree zero.
* Relations: a zigzag identity, the cyclicity of dots, the square of a crossing of equal
  colours, the nilHecke dot slides and those of two colours, the double crossing and the braid
  relations with `Q_ij`, the bubbles of degree zero and of negative degree, a mixed relation, the
  two curls and the decompositions of `E_i F_i` and `F_i E_i` in their first cases.
* Signs: over `ℤ` no non-zero multiple of an identity 2-morphism of `U` of `sl₂` is zero, so the
  dot slide, the curl and the decomposition fail with the opposite sign; for `sl₂ × sl₂` the
  double crossing is not minus the identity, and for `sl₃` the difference `y₁ - y₂` on
  `E_i E_j 1_λ` is not zero, so the double crossing `y₁ + y₂` is neither `2 y₁` nor `2 y₂`.
* `U` is not degenerate: for `sl₂` the identity 2-morphisms of `E 1_{-1}` and of `1_1` and the
  dot on `E 1_{-1}` are not zero; there is no 2-morphism other than zero between shifts of odd
  difference over an odd weight, so `E 1_{-1}{0}` and `E 1_{-1}{1}` are not isomorphic.
-/

namespace KacMoody

universe u v w

open CategoryTheory Bicategory PresentedBicategory QuantumGroup Limits

namespace KhovanovLaudaTwoCategorySanity

section Families

/-- Every formal direct sum is the direct sum of its summands, counted by `Fin n`. -/
theorem exists_iso_biproduct_embedding {C : Type*} [Category C] [Preadditive C] (M : Mat_ C) :
    ∃ (n : ℕ) (Z : Fin n → C), Nonempty (M ≅ ⨁ fun i => (Mat_.embedding C).obj (Z i)) :=
  ⟨Fintype.card M.ι, fun i => M.X ((Fintype.equivFin M.ι).symm i),
    ⟨(Mat_.isoBiproductEmbedding M).trans
      (biproduct.whiskerEquiv (Fintype.equivFin M.ι) fun i => eqToIso (by simp))⟩⟩

end Families

section General

variable {I : Type u} {X : Type v} [AddCommGroup X] (k : Type w) [CommRing k]
  (C : CartanDatum I) (α : I → X) (h : I → X →+ ℤ) (hα : ∀ i j, h i (α j) = C.cartan i j)

/-- The objects of `U` are the weights: every object is the object of exactly one weight. -/
theorem obj_bijective : Function.Bijective (KhovanovLaudaTwoCategory.obj k C α h hα) :=
  ⟨fun _ _ hab => congrArg (fun c : KhovanovLaudaTwoCategory k C α h hα =>
      (show Shifted (KhovanovLaudaTwoCategory.Diagrams k C α h) from c).as.as) hab,
    fun a => ⟨(show Shifted (KhovanovLaudaTwoCategory.Diagrams k C α h) from a).as.as, rfl⟩⟩

omit [CommRing k] in
/-- A signed sequence `x` carries the weight `λ` to `λ + x_X`, where `x_X` is the sum of the
simple roots of the letters of `x` with their signs: the hypothesis of
`KacMoody.KhovanovLaudaTwoCategory.ofSequence` says that `μ = λ + x_X`. -/
theorem wordAct_act_eq_add_sum (x : List (Letter I)) (lam : X) :
    wordAct (act α) x lam = lam + (x.map fun l => ((l.1 : ℤˣ) : ℤ) • α l.2).sum := by
  induction x with
  | nil => simp
  | cons l x ih => rw [wordAct_cons, ih, List.map_cons, List.sum_cons, act]; abel

/-- The 1-morphisms `E_x 1_λ{t}` and `E_y 1_λ{t'}` are equal only when the signed sequences and
the shifts are: `E_x 1_λ{0}` and `E_x 1_λ{1}` are different 1-morphisms. -/
theorem ofSequence_eq_iff (x y : List (Letter I)) (t t' : ℤ) (lam mu : X)
    (hx : wordAct (act α) x lam = mu) (hy : wordAct (act α) y lam = mu) :
    KhovanovLaudaTwoCategory.ofSequence k C α h hα x t lam mu hx =
      KhovanovLaudaTwoCategory.ofSequence k C α h hα y t' lam mu hy ↔ x = y ∧ t = t' := by
  let _ := KhovanovLaudaTwoCategory.diagramGrading k C α h hα
  refine ⟨fun e => ?_, ?_⟩
  · have key : ∀ M : Mat_ ((Shifted.mk (PresentedBicategory.mk lam) :
        Shifted (KhovanovLaudaTwoCategory.Diagrams k C α h)) ⟶ Shifted.mk (mk mu)),
        M = KhovanovLaudaTwoCategory.ofSequence k C α h hα y t' lam mu hy →
        ∀ i : M.ι, (M.X i).hom.1 = y ∧ (M.X i).shift = t' := by
      rintro M rfl i
      exact ⟨rfl, rfl⟩
    exact key _ e PUnit.unit
  · rintro ⟨rfl, rfl⟩
    rfl

/-- The identity 1-morphism of a weight `λ` is `1_λ{0}`: the empty sequence with shift zero. -/
theorem id_eq_ofSequence (lam : X) :
    𝟙 (KhovanovLaudaTwoCategory.obj k C α h hα lam) =
      KhovanovLaudaTwoCategory.ofSequence k C α h hα [] 0 lam lam rfl :=
  rfl

/-- Horizontal composition concatenates the signed sequences and adds the shifts: the composite
of `E_x 1_λ{s}` and `E_y 1_μ{t}` is a direct sum with the single summand `E_y E_x 1_λ{s + t}`,
so it is isomorphic to that 1-morphism. -/
theorem ofSequence_comp_ofSequence (x y : List (Letter I)) (s t : ℤ) (lam mu nu : X)
    (hx : wordAct (act α) x lam = mu) (hy : wordAct (act α) y mu = nu)
    (hxy : wordAct (act α) (y ++ x) lam = nu) :
    Nonempty (KhovanovLaudaTwoCategory.ofSequence k C α h hα x s lam mu hx ≫
        KhovanovLaudaTwoCategory.ofSequence k C α h hα y t mu nu hy ≅
      KhovanovLaudaTwoCategory.ofSequence k C α h hα (y ++ x) (s + t) lam nu hxy) := by
  let _ := KhovanovLaudaTwoCategory.diagramGrading k C α h hα
  obtain ⟨e, -⟩ := CompletionSanity.exists_iso_of_punit
    (C := (Shifted.mk (PresentedBicategory.mk lam) :
      Shifted (KhovanovLaudaTwoCategory.Diagrams k C α h)) ⟶ Shifted.mk (mk nu))
    (KhovanovLaudaTwoCategory.ofSequence k C α h hα x s lam mu hx ≫
      KhovanovLaudaTwoCategory.ofSequence k C α h hα y t mu nu hy)
    (KhovanovLaudaTwoCategory.ofSequence k C α h hα (y ++ x) (s + t) lam nu hxy)
    (Shifted.shift (homMk (y ++ x) hxy) (s + t)) (fun _ => rfl) (fun _ => rfl)
    (hUM := ⟨⟨(PUnit.unit, PUnit.unit)⟩, fun _ => rfl⟩) (hUN := inferInstanceAs (Unique PUnit))
  exact ⟨e⟩

/-- The 1-morphisms of `U` are the finite direct sums of the `E_x 1_λ{t}`: every 1-morphism from
`λ` to `μ` is a direct sum, in its category of 1-morphisms, of finitely many 1-morphisms
`E_x 1_λ{t}` with `x` a signed sequence that carries `λ` to `μ`. -/
theorem exists_iso_biproduct_ofSequence (lam mu : X)
    (F : KhovanovLaudaTwoCategory.obj k C α h hα lam ⟶
      KhovanovLaudaTwoCategory.obj k C α h hα mu) :
    ∃ (n : ℕ) (x : Fin n → List (Letter I)) (t : Fin n → ℤ)
      (hx : ∀ i, wordAct (act α) (x i) lam = mu),
      Nonempty (F ≅ ⨁ fun i =>
        KhovanovLaudaTwoCategory.ofSequence k C α h hα (x i) (t i) lam mu (hx i)) := by
  let _ := KhovanovLaudaTwoCategory.diagramGrading k C α h hα
  obtain ⟨n, Z, ⟨e⟩⟩ := exists_iso_biproduct_embedding
    (C := (Shifted.mk (PresentedBicategory.mk lam) :
      Shifted (KhovanovLaudaTwoCategory.Diagrams k C α h)) ⟶ Shifted.mk (mk mu)) F
  exact ⟨n, fun i => (Z i).hom.1, fun i => (Z i).shift, fun i => (Z i).hom.2, ⟨e⟩⟩

/-- Between direct sums the 2-morphisms are the matrices of 2-morphisms between the summands:
every matrix is the matrix of components of exactly one 2-morphism. -/
theorem existsUnique_hom_biproduct {m n : ℕ} (lam mu : X)
    (f : Fin m → (KhovanovLaudaTwoCategory.obj k C α h hα lam ⟶
      KhovanovLaudaTwoCategory.obj k C α h hα mu))
    (g : Fin n → (KhovanovLaudaTwoCategory.obj k C α h hα lam ⟶
      KhovanovLaudaTwoCategory.obj k C α h hα mu))
    (M : ∀ i j, f i ⟶ g j) :
    ∃! η : ⨁ f ⟶ ⨁ g, ∀ i j, biproduct.ι f i ≫ η ≫ biproduct.π g j = M i j := by
  refine ⟨biproduct.matrix M, fun i j => ?_, fun η hη => ?_⟩
  · simp
  · ext i j
    simpa using hη j i

end General

section TwoMorphisms

variable {I : Type u} {X : Type v} [AddCommGroup X] (k : Type w) [CommRing k]
  (C : CartanDatum I) (α : I → X) (h : I → X →+ ℤ) (hα : ∀ i j, h i (α j) = C.cartan i j)
  {lam mu : X} {x y z : List (Letter I)} (hx : wordAct (act α) x lam = mu)
  (hy : wordAct (act α) y lam = mu) (hz : wordAct (act α) z lam = mu)

/-- The 2-morphisms from `E_x 1_λ{t}` to `E_y 1_λ{t'}` are the classes of the `k`-linear
combinations of diagrams from `x` to `y` that are homogeneous of degree `t - t'`. -/
theorem exists_eq_ofDiagram (t t' : ℤ)
    (η : KhovanovLaudaTwoCategory.ofSequence k C α h hα x t lam mu hx ⟶
      KhovanovLaudaTwoCategory.ofSequence k C α h hα y t' lam mu hy) :
    ∃ (m : PreCell k (Letter I) (Gen I X (LeftGen I X)))
      (hm : m ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) lam x y)
      (hd : m ∈ PreCell.homogeneousPart k (KhovanovLaudaTwoCategory.degree C h) (t - t')),
      η = KhovanovLaudaTwoCategory.ofDiagram k C α h hα hx hy t t' m hm hd := by
  let _ := KhovanovLaudaTwoCategory.diagramGrading k C α h hα
  have η' : Mat_.Hom (KhovanovLaudaTwoCategory.ofSequence k C α h hα x t lam mu hx)
    (KhovanovLaudaTwoCategory.ofSequence k C α h hα y t' lam mu hy) := η
  obtain ⟨m, hm, hd, e⟩ := (mem_grading_deg_iff (KhovanovLaudaTwoCategory.degree C h)
    (fun lam x y _ hρ _ => KLGraded.khovanovLaudaRel_homogeneous k α h C hα lam x y hρ)).1
    (η PUnit.unit PUnit.unit).2
  exact ⟨m, hm, hd, Mat_.hom_ext _ _ fun _ _ => Subtype.ext e.symm⟩

/-- The relations are imposed, and nothing more: the class of a combination of diagrams is the
zero 2-morphism exactly when the combination lies in the span of the diagrams that contain a
relator of Khovanov and Lauda or a difference of two diagrams that differ by the interchange
of two generators at distant heights. -/
theorem ofDiagram_eq_zero_iff (t t' : ℤ) (m : PreCell k (Letter I) (Gen I X (LeftGen I X)))
    (hm : m ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) lam x y)
    (hd : m ∈ PreCell.homogeneousPart k (KhovanovLaudaTwoCategory.degree C h) (t - t')) :
    KhovanovLaudaTwoCategory.ofDiagram k C α h hα hx hy t t' m hm hd = 0 ↔
      m ∈ ideal k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod)
        (khovanovLaudaRel k α h C) lam x y := by
  let _ := KhovanovLaudaTwoCategory.diagramGrading k C α h hα
  have key : cell (homMk x hx : (PresentedBicategory.mk lam :
      KhovanovLaudaTwoCategory.Diagrams k C α h) ⟶ mk mu) (homMk y hy) m hm = 0 ↔
      m ∈ ideal k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod)
        (khovanovLaudaRel k α h C) lam x y :=
    cell_eq_zero_iff
  refine Iff.trans ⟨fun e => ?_, fun e => Mat_.hom_ext _ _ fun _ _ => Subtype.ext e⟩ key
  exact congrArg (fun θ : Mat_.Hom (KhovanovLaudaTwoCategory.ofSequence k C α h hα x t lam mu hx)
    (KhovanovLaudaTwoCategory.ofSequence k C α h hα y t' lam mu hy) =>
      (θ PUnit.unit PUnit.unit).1) e

/-- Two combinations of diagrams give the same 2-morphism of `U` exactly when their difference
lies in the span of the diagrams that contain a relator or an interchange element. -/
theorem ofDiagram_eq_ofDiagram_iff (t t' : ℤ)
    (m m' : PreCell k (Letter I) (Gen I X (LeftGen I X)))
    (hm : m ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) lam x y)
    (hd : m ∈ PreCell.homogeneousPart k (KhovanovLaudaTwoCategory.degree C h) (t - t'))
    (hm' : m' ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) lam x y)
    (hd' : m' ∈ PreCell.homogeneousPart k (KhovanovLaudaTwoCategory.degree C h) (t - t')) :
    KhovanovLaudaTwoCategory.ofDiagram k C α h hα hx hy t t' m hm hd =
        KhovanovLaudaTwoCategory.ofDiagram k C α h hα hx hy t t' m' hm' hd' ↔
      m - m' ∈ ideal k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod)
        (khovanovLaudaRel k α h C) lam x y := by
  let _ := KhovanovLaudaTwoCategory.diagramGrading k C α h hα
  let f : (PresentedBicategory.mk lam : KhovanovLaudaTwoCategory.Diagrams k C α h) ⟶ mk mu :=
    homMk x hx
  let g : (PresentedBicategory.mk lam : KhovanovLaudaTwoCategory.Diagrams k C α h) ⟶ mk mu :=
    homMk y hy
  have key : cell f g m hm = cell f g m' hm' ↔
      m - m' ∈ ideal k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod)
        (khovanovLaudaRel k α h C) lam x y :=
    cell_eq_cell_iff
  refine Iff.trans ⟨fun e => ?_, fun e => Mat_.hom_ext _ _ fun _ _ => Subtype.ext e⟩ key
  exact congrArg (fun θ : Mat_.Hom (KhovanovLaudaTwoCategory.ofSequence k C α h hα x t lam mu hx)
    (KhovanovLaudaTwoCategory.ofSequence k C α h hα y t' lam mu hy) =>
      (θ PUnit.unit PUnit.unit).1) e

/-- The link with the strict 2-category `KacMoody.U`, taken for the matrix
`KacMoody.standardDatum` of the Cartan datum and the bubble parameters one: a homogeneous
combination of diagrams between the words of two 1-morphisms `f` and `g` of `KacMoody.U` is zero
in `U` exactly when its class in `KacMoody.U` is zero. So the 2-morphisms of `U` from
`E_x 1_λ{t}` to `E_y 1_λ{t'}` are the 2-morphisms of `KacMoody.U` between the words `x` and `y`
that are homogeneous of degree `t - t'`. -/
theorem ofDiagram_eq_zero_iff_cell_eq_zero
    [Fact (IsBubbleCompatible α h (standardDatum k C) fun _ _ => 1)]
    {a b : U k α h (standardDatum k C) fun _ _ => 1}
    (f g : a ⟶ b) (t t' : ℤ) (m : PreCell k (Letter I) (Gen I X (LeftGen I X)))
    (hm : m ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod)
      a.as f.1 g.1)
    (hd : m ∈ PreCell.homogeneousPart k (KhovanovLaudaTwoCategory.degree C h) (t - t')) :
    KhovanovLaudaTwoCategory.ofDiagram k C α h hα f.2 g.2 t t' m hm hd = 0 ↔
      cell f g m hm = (0 : f ⟶ g) := by
  have e : khovanovLaudaRel k α h C = fun lam x y =>
      coreRel k α (standardDatum k C) lam x y ∪
        extendedRel k α h (fun _ _ => 1) lam x y := by
    funext lam x y
    exact KLGraded.khovanovLaudaRel_eq_union k α h C hα lam x y
  rw [ofDiagram_eq_zero_iff, e]
  exact cell_eq_zero_iff.symm

/-- Every relator of Khovanov and Lauda is zero in `U`, in each degree in which it is
homogeneous. -/
theorem ofDiagram_eq_zero_of_mem_khovanovLaudaRel (t t' : ℤ)
    (ρ : PreCell k (Letter I) (Gen I X (LeftGen I X))) (hρ : ρ ∈ khovanovLaudaRel k α h C lam x y)
    (hm : ρ ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) lam x y)
    (hd : ρ ∈ PreCell.homogeneousPart k (KhovanovLaudaTwoCategory.degree C h) (t - t')) :
    KhovanovLaudaTwoCategory.ofDiagram k C α h hα hx hy t t' ρ hm hd = 0 :=
  (ofDiagram_eq_zero_iff k C α h hα hx hy t t' ρ hm hd).2 (mem_ideal_of_mem hρ hm)

/-- The 2-morphisms are `k`-linear combinations of diagrams: the class of a combination is the
combination of the classes. -/
theorem ofDiagram_smul_add (t t' : ℤ) (r : k)
    (m m' : PreCell k (Letter I) (Gen I X (LeftGen I X)))
    (hm : m ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) lam x y)
    (hd : m ∈ PreCell.homogeneousPart k (KhovanovLaudaTwoCategory.degree C h) (t - t'))
    (hm' : m' ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) lam x y)
    (hd' : m' ∈ PreCell.homogeneousPart k (KhovanovLaudaTwoCategory.degree C h) (t - t'))
    (hs : r • m + m' ∈
      cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) lam x y)
    (hsd : r • m + m' ∈
      PreCell.homogeneousPart k (KhovanovLaudaTwoCategory.degree C h) (t - t')) :
    KhovanovLaudaTwoCategory.ofDiagram k C α h hα hx hy t t' (r • m + m') hs hsd =
      r • KhovanovLaudaTwoCategory.ofDiagram k C α h hα hx hy t t' m hm hd +
        KhovanovLaudaTwoCategory.ofDiagram k C α h hα hx hy t t' m' hm' hd' :=
  rfl

/-- Vertical composition stacks diagrams and adds their degrees: the composite of the classes
of `m`, of degree `t - t'`, and of `n`, of degree `t' - t''`, is the class of the product
`m * n`, in which `n` is drawn above `m`. -/
theorem ofDiagram_comp_ofDiagram (t t' t'' : ℤ)
    (m n : PreCell k (Letter I) (Gen I X (LeftGen I X)))
    (hm : m ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) lam x y)
    (hd : m ∈ PreCell.homogeneousPart k (KhovanovLaudaTwoCategory.degree C h) (t - t'))
    (hn : n ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) lam y z)
    (hd' : n ∈ PreCell.homogeneousPart k (KhovanovLaudaTwoCategory.degree C h) (t' - t''))
    (hmn : m * n ∈
      cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) lam x z)
    (hmnd : m * n ∈
      PreCell.homogeneousPart k (KhovanovLaudaTwoCategory.degree C h) (t - t'')) :
    KhovanovLaudaTwoCategory.ofDiagram k C α h hα hx hy t t' m hm hd ≫
        KhovanovLaudaTwoCategory.ofDiagram k C α h hα hy hz t' t'' n hn hd' =
      KhovanovLaudaTwoCategory.ofDiagram k C α h hα hx hz t t'' (m * n) hmn hmnd := by
  let _ := KhovanovLaudaTwoCategory.diagramGrading k C α h hα
  refine Mat_.hom_ext _ _ fun i j => ?_
  change ∑ l : PUnit, _ = _
  rw [Fintype.sum_unique]
  rfl

/-- The identity 2-morphism of `E_x 1_λ{t}` is the class of the empty diagram, of degree
zero. -/
theorem id_ofSequence_eq_ofDiagram (t : ℤ)
    (hm : (1 : PreCell k (Letter I) (Gen I X (LeftGen I X))) ∈
      cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) lam x x)
    (hd : (1 : PreCell k (Letter I) (Gen I X (LeftGen I X))) ∈
      PreCell.homogeneousPart k (KhovanovLaudaTwoCategory.degree C h) (t - t)) :
    𝟙 (KhovanovLaudaTwoCategory.ofSequence k C α h hα x t lam mu hx) =
      KhovanovLaudaTwoCategory.ofDiagram k C α h hα hx hx t t 1 hm hd := by
  let _ := KhovanovLaudaTwoCategory.diagramGrading k C α h hα
  refine Mat_.hom_ext _ _ fun i j => ?_
  exact (Mat_.id_apply_self _ _).trans rfl

end TwoMorphisms

section Degrees

variable {I : Type u} {X : Type v} [AddCommGroup X] (k : Type w) [CommRing k]
  (C : CartanDatum I) (α : I → X) (h : I → X →+ ℤ)

/-- A dot on an upward strand `E_i` has degree `i · i`, and a crossing of upward strands `E_i`
and `E_j` has degree `-(i · j)`. -/
theorem degree_dot_and_degree_cross (i j : I) (lam : X) :
    KhovanovLaudaTwoCategory.degree C h (Gen.dot i lam) = C.pairing i i ∧
      KhovanovLaudaTwoCategory.degree C h (Gen.cross i j lam) = -C.pairing i j := by
  constructor
  · rw [CartanDatum.pairing, C.cartan_diag, mul_comm]
    rfl
  · rfl

/-- The cup `1_λ ⇒ F_i E_i 1_λ` and the cap `F_i E_i 1_λ ⇒ 1_λ` have degree
`c_{+i,λ} = d_i (1 + ⟨h_i, λ⟩)`; the cap `E_i F_i 1_λ ⇒ 1_λ` and the cup `1_λ ⇒ E_i F_i 1_λ` have
degree `c_{-i,λ} = d_i (1 - ⟨h_i, λ⟩)`. -/
theorem degree_cups_and_caps (i : I) (lam : X) :
    KhovanovLaudaTwoCategory.degree C h (Gen.unit i lam) = C.d i * (1 + h i lam) ∧
      KhovanovLaudaTwoCategory.degree C h (Gen.lcounit i lam) = C.d i * (1 + h i lam) ∧
      KhovanovLaudaTwoCategory.degree C h (Gen.counit i lam) = C.d i * (1 - h i lam) ∧
      KhovanovLaudaTwoCategory.degree C h (Gen.lunit i lam) = C.d i * (1 - h i lam) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The generating diagrams go between the following signed sequences: a dot from `E_i` to
`E_i`; a crossing from `E_i E_j` to `E_j E_i`; the cups from the empty sequence to `F_i E_i` and
to `E_i F_i`; the caps from `E_i F_i` and from `F_i E_i` to the empty sequence. -/
theorem gen_mem_cells (i j : I) (lam : X) :
    gen k α lam [] (Gen.dot i) [] ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom)
        (Gen.cod leftCod) lam [(1, i)] [(1, i)] ∧
      gen k α lam [] (Gen.cross i j) [] ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom)
        (Gen.cod leftCod) lam [(1, i), (1, j)] [(1, j), (1, i)] ∧
      gen k α lam [] (Gen.unit i) [] ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom)
        (Gen.cod leftCod) lam [] [(-1, i), (1, i)] ∧
      gen k α lam [] (Gen.lunit i) [] ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom)
        (Gen.cod leftCod) lam [] [(1, i), (-1, i)] ∧
      gen k α lam [] (Gen.counit i) [] ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom)
        (Gen.cod leftCod) lam [(1, i), (-1, i)] [] ∧
      gen k α lam [] (Gen.lcounit i) [] ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom)
        (Gen.cod leftCod) lam [(-1, i), (1, i)] [] :=
  ⟨gen_dot_mem_cells lam [] i [], gen_cross_mem_cells lam [] i j [],
    gen_unit_mem_cells lam [] i [], gen_lunit_mem_cells lam [] i [],
    gen_counit_mem_cells lam [] i [], gen_lcounit_mem_cells lam [] i []⟩

/-- A diagram with one generator, between any two words of strands, is homogeneous of the
degree of its generator; so a dot is a 2-morphism from `E_i 1_λ{t + i · i}` to `E_i 1_λ{t}`, and
likewise for the crossings, cups and caps. -/
theorem gen_mem_homogeneousPart_degree (lam : X) (u v : List (Letter I))
    (g : X → Gen I X (LeftGen I X)) :
    gen k α lam u g v ∈ PreCell.homogeneousPart k (KhovanovLaudaTwoCategory.degree C h)
      (KhovanovLaudaTwoCategory.degree C h (g (wordAct (act α) v lam))) :=
  ι_mem_homogeneousPart (u, g _, v)

/-- A dot is not homogeneous of degree zero, over a ring that is not trivial: it gives no
2-morphism from `E_i 1_λ{t}` to `E_i 1_λ{t}`. -/
theorem gen_dot_notMem_homogeneousPart_zero [Nontrivial k] (lam : X) (u v : List (Letter I))
    (i : I) :
    gen k α lam u (Gen.dot i) v ∉
      PreCell.homogeneousPart k (KhovanovLaudaTwoCategory.degree C h) 0 := by
  intro h0
  have h1 := proj_of_mem (gen_mem_homogeneousPart_degree k C α h lam u v (Gen.dot i))
    (KhovanovLaudaTwoCategory.degree C h (Gen.dot i (wordAct (act α) v lam)))
  have h2 := proj_of_mem h0
    (KhovanovLaudaTwoCategory.degree C h (Gen.dot i (wordAct (act α) v lam)))
  have hne : KhovanovLaudaTwoCategory.degree C h (Gen.dot i (wordAct (act α) v lam)) ≠ 0 := by
    have hd := C.d_pos i
    change 2 * (C.d i : ℤ) ≠ 0
    omega
  rw [if_pos rfl] at h1
  rw [if_neg hne, h1] at h2
  exact FreeAlgebra.ι_ne_zero _ h2

/-- A degree that no generator has: over a ring that is not trivial, the clockwise bubble of
colour `i` with `m` dots in the region `λ` is homogeneous of degree `2 d_i (m + 1 - ⟨h_i, λ⟩)`,
the sum of the degrees `c_{-i,λ}` of its cup and of its cap and of the degrees `i · i` of its
`m` dots, and of no other degree. -/
theorem bubbleCW_mem_homogeneousPart_iff [Nontrivial k] (i : I) (lam : X) (m : ℕ) (n : ℤ) :
    bubbleCW k α lam i m ∈ PreCell.homogeneousPart k (KhovanovLaudaTwoCategory.degree C h) n ↔
      n = 2 * C.d i * (m + 1 - h i lam) := by
  have hb : bubbleCW k α lam i m ∈
      PreCell.homogeneousPart k (KhovanovLaudaTwoCategory.degree C h)
        (2 * C.d i * (m + 1 - h i lam)) := by
    refine mem_homogeneousPart_of_eq (mul_mem_homogeneousPart (mul_mem_homogeneousPart
      (gen_mem_homogeneousPart_degree k C α h lam [] [] (Gen.lunit i))
      (pow_mem_homogeneousPart
        (gen_mem_homogeneousPart_degree k C α h lam [] [(-1, i)] (Gen.dot i)) m))
      (gen_mem_homogeneousPart_degree k C α h lam [] [] (Gen.counit i))) ?_
    change (C.d i : ℤ) * (1 - h i lam) + (m : ℤ) * (2 * (C.d i : ℤ)) +
      (C.d i : ℤ) * (1 - h i lam) = _
    ring
  refine ⟨fun hn => ?_, fun hn => hn ▸ hb⟩
  by_contra hne
  have h1 := proj_of_mem hb n
  rw [proj_of_mem hn n, if_pos rfl, if_neg hne] at h1
  have h2 := congrArg (FreeAlgebra.lift k fun _ => (1 : k)) h1
  simp [bubbleCW, gen] at h2

end Degrees

section Relations

variable {I : Type u} {X : Type v} [AddCommGroup X] (k : Type w) [CommRing k]
  (C : CartanDatum I) (α : I → X) (h : I → X →+ ℤ) (hα : ∀ i j, h i (α j) = C.cartan i j)

/-- The zigzag identity of the cup `η : 1 ⇒ F_i E_i` and the cap `ε : E_i F_i ⇒ 1` on the strand
`E_i 1_λ` holds in `U`. -/
theorem ofDiagram_zigzag (i : I) (lam mu : X) (hx : wordAct (act α) [(1, i)] lam = mu) (t : ℤ)
    (hm : gen k α lam [(1, i)] (Gen.unit i) [] * gen k α lam [] (Gen.counit i) [(1, i)] ∈
      cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) lam
        [(1, i)] [(1, i)])
    (hd : gen k α lam [(1, i)] (Gen.unit i) [] * gen k α lam [] (Gen.counit i) [(1, i)] ∈
      PreCell.homogeneousPart k (KhovanovLaudaTwoCategory.degree C h) (t - t)) :
    KhovanovLaudaTwoCategory.ofDiagram k C α h hα hx hx t t
        (gen k α lam [(1, i)] (Gen.unit i) [] * gen k α lam [] (Gen.counit i) [(1, i)]) hm hd =
      𝟙 (KhovanovLaudaTwoCategory.ofSequence k C α h hα [(1, i)] t lam mu hx) := by
  have h1 := one_mem_cells (k := k) (act := act α) (reg := Gen.reg leftReg)
    (dom := Gen.dom leftDom) (cod := Gen.cod leftCod) lam [(1, i)]
  rw [id_ofSequence_eq_ofDiagram k C α h hα hx t h1
    (mem_homogeneousPart_of_eq one_mem_homogeneousPart (sub_self t).symm),
    ofDiagram_eq_ofDiagram_iff]
  exact mem_ideal_of_mem (And.intro hα <| Or.inl ⟨i, rfl, rfl, rfl⟩) (sub_mem hm h1)

/-- The square of the crossing of two strands of the same colour is zero in `U`. -/
theorem ofDiagram_cross_mul_cross (i : I) (lam mu : X)
    (hx : wordAct (act α) [(1, i), (1, i)] lam = mu) (t t' : ℤ)
    (hm : gen k α lam [] (Gen.cross i i) [] * gen k α lam [] (Gen.cross i i) [] ∈
      cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) lam
        [(1, i), (1, i)] [(1, i), (1, i)])
    (hd : gen k α lam [] (Gen.cross i i) [] * gen k α lam [] (Gen.cross i i) [] ∈
      PreCell.homogeneousPart k (KhovanovLaudaTwoCategory.degree C h) (t - t')) :
    KhovanovLaudaTwoCategory.ofDiagram k C α h hα hx hx t t'
      (gen k α lam [] (Gen.cross i i) [] * gen k α lam [] (Gen.cross i i) []) hm hd = 0 :=
  ofDiagram_eq_zero_of_mem_khovanovLaudaRel k C α h hα hx hx t t' _
    (And.intro hα <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
      Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
      Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨i, rfl, rfl, rfl⟩) hm hd

/-- The bubbles of degree zero are identities in `U`: the clockwise bubble of colour `i` with
`⟨h_i, λ⟩ - 1` dots in the region `λ` is the identity 2-morphism of `1_λ{0}`, the identity
1-morphism of `λ`. -/
theorem ofDiagram_bubbleCW (i : I) (lam : X) (m : ℕ) (hml : (m : ℤ) = h i lam - 1)
    (hx : wordAct (act α) [] lam = lam)
    (hm : bubbleCW k α lam i m ∈
      cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) lam [] [])
    (hd : bubbleCW k α lam i m ∈
      PreCell.homogeneousPart k (KhovanovLaudaTwoCategory.degree C h) (0 - 0)) :
    KhovanovLaudaTwoCategory.ofDiagram k C α h hα hx hx 0 0 (bubbleCW k α lam i m) hm hd =
      𝟙 (KhovanovLaudaTwoCategory.ofSequence k C α h hα [] 0 lam lam hx) := by
  have h1 := one_mem_cells (k := k) (act := act α) (reg := Gen.reg leftReg)
    (dom := Gen.dom leftDom) (cod := Gen.cod leftCod) lam []
  rw [id_ofSequence_eq_ofDiagram k C α h hα hx 0 h1
    (mem_homogeneousPart_of_eq one_mem_homogeneousPart (sub_self 0).symm),
    ofDiagram_eq_ofDiagram_iff]
  exact mem_ideal_of_mem (And.intro hα <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
    Or.inl ⟨i, m, hml, rfl, rfl, rfl⟩) (sub_mem hm h1)

/-- The bubbles of negative degree are zero in `U`: a clockwise bubble of colour `i` with fewer
than `⟨h_i, λ⟩ - 1` dots in the region `λ` is the zero 2-morphism. -/
theorem ofDiagram_bubbleCW_eq_zero (i : I) (lam : X) (m : ℕ) (hml : (m : ℤ) < h i lam - 1)
    (hx : wordAct (act α) [] lam = lam) (t t' : ℤ)
    (hm : bubbleCW k α lam i m ∈
      cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) lam [] [])
    (hd : bubbleCW k α lam i m ∈
      PreCell.homogeneousPart k (KhovanovLaudaTwoCategory.degree C h) (t - t')) :
    KhovanovLaudaTwoCategory.ofDiagram k C α h hα hx hx t t' (bubbleCW k α lam i m) hm hd = 0 :=
  ofDiagram_eq_zero_of_mem_khovanovLaudaRel k C α h hα hx hx t t' _
    (And.intro hα <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨i, m, hml, rfl, rfl, rfl⟩)
    hm hd

/-- The zigzag identity with nothing assumed of the diagram: the cup `η : 1 ⇒ F_i E_i` on the
right of the strand `E_i 1_λ` followed by the cap `ε : E_i F_i ⇒ 1` on its left is a diagram from
`E_i` to `E_i`, it is homogeneous of degree `0`, and its class is the identity 2-morphism of
`E_i 1_λ{t}`. -/
theorem exists_ofDiagram_zigzag (i : I) (lam mu : X) (hx : wordAct (act α) [(1, i)] lam = mu)
    (t : ℤ) :
    ∃ hm hd, KhovanovLaudaTwoCategory.ofDiagram k C α h hα hx hx t t
        (gen k α lam [(1, i)] (Gen.unit i) [] * gen k α lam [] (Gen.counit i) [(1, i)]) hm hd =
      𝟙 (KhovanovLaudaTwoCategory.ofSequence k C α h hα [(1, i)] t lam mu hx) := by
  have hm : gen k α lam [(1, i)] (Gen.unit i) [] * gen k α lam [] (Gen.counit i) [(1, i)] ∈
      cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) lam
        [(1, i)] [(1, i)] :=
    mul_mem_cells (gen_unit_mem_cells lam [(1, i)] i []) (gen_counit_mem_cells lam [] i [(1, i)])
  have hd : gen k α lam [(1, i)] (Gen.unit i) [] * gen k α lam [] (Gen.counit i) [(1, i)] ∈
      PreCell.homogeneousPart k (KhovanovLaudaTwoCategory.degree C h) (t - t) := by
    refine mem_homogeneousPart_of_eq (mul_mem_homogeneousPart
      (gen_mem_homogeneousPart_degree k C α h lam [(1, i)] [] (Gen.unit i))
      (gen_mem_homogeneousPart_degree k C α h lam [] [(1, i)] (Gen.counit i))) ?_
    change (C.d i : ℤ) * (1 + h i lam) +
      (C.d i : ℤ) * (1 - h i (lam + ((1 : ℤˣ) : ℤ) • α i)) = t - t
    rw [map_add, map_zsmul, hα, C.cartan_diag, Units.val_one]
    ring
  exact ⟨hm, hd, ofDiagram_zigzag k C α h hα i lam mu hx t hm hd⟩

/-- The bubble of degree zero with nothing assumed of the diagram: for `m = ⟨h_i, λ⟩ - 1` the
clockwise bubble of colour `i` with `m` dots in the region `λ` is a diagram from the empty
sequence to itself, it is homogeneous of degree `0`, and its class is the identity 2-morphism
of `1_λ{0}`. -/
theorem exists_ofDiagram_bubbleCW (i : I) (lam : X) (m : ℕ) (hml : (m : ℤ) = h i lam - 1)
    (hx : wordAct (act α) [] lam = lam) :
    ∃ hm hd,
      KhovanovLaudaTwoCategory.ofDiagram k C α h hα hx hx 0 0 (bubbleCW k α lam i m) hm hd =
        𝟙 (KhovanovLaudaTwoCategory.ofSequence k C α h hα [] 0 lam lam hx) := by
  have hd : bubbleCW k α lam i m ∈
      PreCell.homogeneousPart k (KhovanovLaudaTwoCategory.degree C h) (0 - 0) :=
    mem_homogeneousPart_of_eq (bubbleCW_mem_homogeneousPart (C := C) (h := h) lam i m)
      (by rw [hml]; ring)
  exact ⟨bubbleCW_mem_cells lam i m, hd,
    ofDiagram_bubbleCW k C α h hα i lam m hml hx (bubbleCW_mem_cells lam i m) hd⟩

/-- A mixed relation: for colours `i ≠ j` the sideways crossing `σ : E_i F_j ⇒ F_j E_i` followed
by `σ' : F_j E_i ⇒ E_i F_j` is the identity 2-morphism of `E_i F_j 1_λ`. -/
theorem ofDiagram_sigma_mul_sigma' (i j : I) (hij : i ≠ j) (lam mu : X)
    (hx : wordAct (act α) [(1, i), (-1, j)] lam = mu) (t : ℤ)
    (hm : sigma k α lam i j * sigma' k α lam i j ∈
      cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) lam
        [(1, i), (-1, j)] [(1, i), (-1, j)])
    (hd : sigma k α lam i j * sigma' k α lam i j ∈
      PreCell.homogeneousPart k (KhovanovLaudaTwoCategory.degree C h) (t - t)) :
    KhovanovLaudaTwoCategory.ofDiagram k C α h hα hx hx t t
        (sigma k α lam i j * sigma' k α lam i j) hm hd =
      𝟙 (KhovanovLaudaTwoCategory.ofSequence k C α h hα [(1, i), (-1, j)] t lam mu hx) := by
  have h1 := one_mem_cells (k := k) (act := act α) (reg := Gen.reg leftReg)
    (dom := Gen.dom leftDom) (cod := Gen.cod leftCod) lam [(1, i), (-1, j)]
  rw [id_ofSequence_eq_ofDiagram k C α h hα hx t h1
    (mem_homogeneousPart_of_eq one_mem_homogeneousPart (sub_self t).symm),
    ofDiagram_eq_ofDiagram_iff]
  exact mem_ideal_of_mem (And.intro hα <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
    Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
    Or.inl ⟨i, j, hij, rfl, rfl, rfl⟩) (sub_mem hm h1)

/-- Horizontal composition with a 1-morphism draws its strands beside the diagrams and keeps
their degree: whiskering the class of `m`, a 2-morphism from `E_x 1_μ{t}` to `E_y 1_μ{t'}`, on
the left by `E_z 1_λ{s}` gives, along isomorphisms of the two composites with
`E_x E_z 1_λ{s + t}` and `E_y E_z 1_λ{s + t'}`, the class of the combination of the diagrams of
`m` with the strands of `z` written after every layer. -/
theorem ofSequence_whiskerLeft_ofDiagram (z x y : List (Letter I)) (s t t' : ℤ) (lam mu nu : X)
    (hz : wordAct (act α) z lam = mu) (hx : wordAct (act α) x mu = nu)
    (hy : wordAct (act α) y mu = nu) (hxz : wordAct (act α) (x ++ z) lam = nu)
    (hyz : wordAct (act α) (y ++ z) lam = nu)
    (m : PreCell k (Letter I) (Gen I X (LeftGen I X)))
    (hm : m ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) mu x y)
    (hd : m ∈ PreCell.homogeneousPart k (KhovanovLaudaTwoCategory.degree C h) (t - t'))
    (hm' : whisk k [] z m ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom)
      (Gen.cod leftCod) lam (x ++ z) (y ++ z))
    (hd' : whisk k [] z m ∈
      PreCell.homogeneousPart k (KhovanovLaudaTwoCategory.degree C h) (s + t - (s + t'))) :
    ∃ (e : KhovanovLaudaTwoCategory.ofSequence k C α h hα z s lam mu hz ≫
          KhovanovLaudaTwoCategory.ofSequence k C α h hα x t mu nu hx ≅
        KhovanovLaudaTwoCategory.ofSequence k C α h hα (x ++ z) (s + t) lam nu hxz)
      (e' : KhovanovLaudaTwoCategory.ofSequence k C α h hα z s lam mu hz ≫
          KhovanovLaudaTwoCategory.ofSequence k C α h hα y t' mu nu hy ≅
        KhovanovLaudaTwoCategory.ofSequence k C α h hα (y ++ z) (s + t') lam nu hyz),
      KhovanovLaudaTwoCategory.ofSequence k C α h hα z s lam mu hz ◁
          KhovanovLaudaTwoCategory.ofDiagram k C α h hα hx hy t t' m hm hd =
        e.hom ≫ KhovanovLaudaTwoCategory.ofDiagram k C α h hα hxz hyz (s + t) (s + t')
          (whisk k [] z m) hm' hd' ≫ e'.inv := by
  let _ := KhovanovLaudaTwoCategory.diagramGrading k C α h hα
  have hU : Unique (PUnit.{1} × PUnit.{1}) := ⟨⟨(PUnit.unit, PUnit.unit)⟩, fun _ => rfl⟩
  obtain ⟨e, he⟩ := CompletionSanity.exists_iso_of_punit
    (C := (Shifted.mk (PresentedBicategory.mk lam) :
      Shifted (KhovanovLaudaTwoCategory.Diagrams k C α h)) ⟶ Shifted.mk (mk nu))
    (KhovanovLaudaTwoCategory.ofSequence k C α h hα z s lam mu hz ≫
      KhovanovLaudaTwoCategory.ofSequence k C α h hα x t mu nu hx)
    (KhovanovLaudaTwoCategory.ofSequence k C α h hα (x ++ z) (s + t) lam nu hxz)
    (Shifted.shift (homMk (x ++ z) hxz) (s + t)) (fun _ => rfl) (fun _ => rfl)
    (hUM := hU) (hUN := inferInstanceAs (Unique PUnit))
  obtain ⟨e', he'⟩ := CompletionSanity.exists_iso_of_punit
    (C := (Shifted.mk (PresentedBicategory.mk lam) :
      Shifted (KhovanovLaudaTwoCategory.Diagrams k C α h)) ⟶ Shifted.mk (mk nu))
    (KhovanovLaudaTwoCategory.ofSequence k C α h hα z s lam mu hz ≫
      KhovanovLaudaTwoCategory.ofSequence k C α h hα y t' mu nu hy)
    (KhovanovLaudaTwoCategory.ofSequence k C α h hα (y ++ z) (s + t') lam nu hyz)
    (Shifted.shift (homMk (y ++ z) hyz) (s + t')) (fun _ => rfl) (fun _ => rfl)
    (hUM := hU) (hUN := inferInstanceAs (Unique PUnit))
  let eU : KhovanovLaudaTwoCategory.ofSequence k C α h hα z s lam mu hz ≫
        KhovanovLaudaTwoCategory.ofSequence k C α h hα x t mu nu hx ≅
      KhovanovLaudaTwoCategory.ofSequence k C α h hα (x ++ z) (s + t) lam nu hxz := e
  let eU' : KhovanovLaudaTwoCategory.ofSequence k C α h hα z s lam mu hz ≫
        KhovanovLaudaTwoCategory.ofSequence k C α h hα y t' mu nu hy ≅
      KhovanovLaudaTwoCategory.ofSequence k C α h hα (y ++ z) (s + t') lam nu hyz := e'
  refine ⟨eU, eU', ?_⟩
  rw [← Category.assoc, Iso.eq_comp_inv]
  refine Mat_.hom_ext _ _ fun i j => ?_
  change ∑ a : PUnit × PUnit, _ = ∑ b : PUnit, _
  rw [Fintype.sum_unique, Fintype.sum_unique]
  have h1 : e'.hom (PUnit.unit, PUnit.unit) j =
      𝟙 (Shifted.shift (homMk (y ++ z) hyz :
        (PresentedBicategory.mk lam : KhovanovLaudaTwoCategory.Diagrams k C α h) ⟶ mk nu)
        (s + t')) :=
    (he' _ _).trans ((eqToHom_trans _ _).trans rfl)
  have h2 : e.hom i PUnit.unit =
      𝟙 (Shifted.shift (homMk (x ++ z) hxz :
        (PresentedBicategory.mk lam : KhovanovLaudaTwoCategory.Diagrams k C α h) ⟶ mk nu)
        (s + t)) :=
    (he _ _).trans ((eqToHom_trans _ _).trans rfl)
  refine (congrArg (_ ≫ ·) h1).trans ((Category.comp_id _).trans
    (Eq.trans ?_ ((Category.id_comp _).symm.trans (congrArg (· ≫ _) h2.symm))))
  let F : Mat_ ((Shifted.mk (PresentedBicategory.mk lam) :
      Shifted (KhovanovLaudaTwoCategory.Diagrams k C α h)) ⟶ Shifted.mk (mk mu)) :=
    KhovanovLaudaTwoCategory.ofSequence k C α h hα z s lam mu hz
  have h3 : (𝟙 F : Mat_.Hom F F) PUnit.unit PUnit.unit = 𝟙 (F.X PUnit.unit) :=
    Mat_.id_apply_self F PUnit.unit
  let f : (PresentedBicategory.mk lam : KhovanovLaudaTwoCategory.Diagrams k C α h) ⟶ mk mu :=
    homMk z hz
  let g : (PresentedBicategory.mk mu : KhovanovLaudaTwoCategory.Diagrams k C α h) ⟶ mk nu :=
    homMk x hx
  let g' : (PresentedBicategory.mk mu : KhovanovLaudaTwoCategory.Diagrams k C α h) ⟶ mk nu :=
    homMk y hy
  have h4 : ((KhovanovLaudaTwoCategory.ofSequence k C α h hα z s lam mu hz ◁
      KhovanovLaudaTwoCategory.ofDiagram k C α h hα hx hy t t' m hm hd)
      i (PUnit.unit, PUnit.unit)).1 =
      ((𝟙 F : Mat_.Hom F F) PUnit.unit PUnit.unit).1 ▷ g ≫ f ◁ cell g g' m hm :=
    rfl
  refine Subtype.ext (h4.trans ?_)
  rw [h3]
  exact (congrArg (· ≫ f ◁ cell g g' m hm) (id_whiskerRight f g)).trans (Category.id_comp _)

/-- Horizontal composition in `U` is `k`-bilinear. -/
theorem whiskerLeft_smul_add_and_smul_add_whiskerRight
    {a b c : KhovanovLaudaTwoCategory k C α h hα} :
    (∀ (f : a ⟶ b) {g g' : b ⟶ c} (r : k) (η θ : g ⟶ g'),
        f ◁ (r • η + θ) = r • f ◁ η + f ◁ θ) ∧
      ∀ {f f' : a ⟶ b} (r : k) (η θ : f ⟶ f') (g : b ⟶ c),
        (r • η + θ) ▷ g = r • η ▷ g + θ ▷ g :=
  ⟨fun f _ _ r η θ => (KhovanovLaudaTwoCategory k C α h hα).str.2.2.2.2.1 f r η θ,
    fun r η θ g => (KhovanovLaudaTwoCategory k C α h hα).str.2.2.2.2.2 r η θ g⟩

end Relations

section RankOne

open RankOne

/-- For `sl₂` a signed sequence carries an odd weight to an odd weight. -/
theorem odd_wordAct_root (v : List (Letter Unit)) {a : ℤ} (ha : Odd a) :
    Odd (wordAct (act root) v a) := by
  induction v with
  | nil => exact ha
  | cons l v ih =>
    rw [wordAct_cons]
    change Odd (wordAct (act root) v a + ((l.1 : ℤˣ) : ℤ) * 2)
    exact ih.add_even (even_two.mul_left _)

/-- For `sl₂` a generating diagram in a region of odd weight has even degree. -/
theorem even_degree_of_odd_reg (C : CartanDatum Unit) (g : Gen Unit ℤ (LeftGen Unit ℤ))
    (hg : Odd (Gen.reg leftReg g)) : Even (KhovanovLaudaTwoCategory.degree C coroot g) := by
  rcases g with ⟨i, lam⟩ | ⟨i, j, lam⟩ | ⟨i, lam⟩ | ⟨i, lam⟩ | ⟨i, lam⟩ | ⟨i, lam⟩
  · exact even_two.mul_right _
  · change Even (-((C.d i : ℤ) * C.cartan i j))
    rw [show C.cartan i j = 2 from C.cartan_diag ()]
    exact (even_two.mul_left _).neg
  · exact (odd_one.add_odd hg).mul_left _
  · exact (odd_one.sub_odd hg).mul_left _
  · exact (odd_one.sub_odd hg).mul_left _
  · exact (odd_one.add_odd hg).mul_left _

/-- For `sl₂` a diagram over an odd weight has even degree. -/
theorem even_layersDeg_of_isDiag (C : CartanDatum Unit) {a : ℤ} (ha : Odd a)
    {x y : List (Letter Unit)} {d : List (Layer (Letter Unit) (Gen Unit ℤ (LeftGen Unit ℤ)))}
    (hd : IsDiag (act root) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) a x y d) :
    Even (layersDeg (KhovanovLaudaTwoCategory.degree C coroot) d) := by
  induction d generalizing x with
  | nil => exact ⟨0, rfl⟩
  | cons l d ih =>
    obtain ⟨h1, -, -, h4⟩ := hd
    rw [layersDeg_cons]
    exact (even_degree_of_odd_reg C _ (h1 ▸ odd_wordAct_root _ ha)).add (ih h4)

variable {k : Type w} [CommRing k] [Nontrivial k] (C : CartanDatum Unit)
  (hα : ∀ i j, coroot i (root j) = C.cartan i j)

/-- For `sl₂`, with the weights `ℤ`, the simple root `2` and `⟨h, λ⟩ = λ`, over a ring that is
not trivial, the relations do not collapse `U`: the identity 2-morphism of `E_x 1_b{t}` is not
zero when the sequence `x` stays in the weights `-1` and `1` of the two-dimensional
representation. -/
theorem id_ofSequence_ne_zero (x : List (Letter Unit)) (t : ℤ) (b mu : ℤ)
    (hx : wordAct (act root) x b = mu) (hs : Supported (act root) support b x) :
    𝟙 (KhovanovLaudaTwoCategory.ofSequence k C root coroot hα x t b mu hx) ≠ 0 := by
  intro e
  have h1 := one_mem_cells (k := k) (act := act root) (reg := Gen.reg leftReg)
    (dom := Gen.dom leftDom) (cod := Gen.cod leftCod) b x
  rw [id_ofSequence_eq_ofDiagram k C root coroot hα hx t h1
    (mem_homogeneousPart_of_eq one_mem_homogeneousPart (sub_self t).symm),
    ofDiagram_eq_zero_iff] at e
  have h2 := charHom_eq_zero_of_mem_ideal (fun b x y ρ hρ _ hx hy =>
    KhovanovLaudaRelations.khovanovLaudaRel_rankOne C (0 : k) b x y hρ hx hy) hs hs e
  rw [map_one] at h2
  exact one_ne_zero h2

/-- For `sl₂` the identity 2-morphism of `E 1_{-1}{0}` is not zero, and neither is the identity
2-morphism of `1_1{0}`, the identity 1-morphism of the weight `1`: the endomorphisms of `1_λ` are
not all zero. -/
theorem id_E_ne_zero_and_id_one_ne_zero (hx : wordAct (act root) [(1, ())] (-1) = 1)
    (hx' : wordAct (act root) [] 1 = 1) :
    𝟙 (KhovanovLaudaTwoCategory.ofSequence k C root coroot hα [(1, ())] 0 (-1) 1 hx) ≠ 0 ∧
      𝟙 (KhovanovLaudaTwoCategory.ofSequence k C root coroot hα [] 0 1 1 hx') ≠ 0 :=
  ⟨id_ofSequence_ne_zero C hα _ 0 (-1) 1 hx supported_E,
    id_ofSequence_ne_zero C hα [] 0 1 1 hx' (Or.inr rfl)⟩

/-- For `sl₂` the dot on `E 1_{-1}` is not zero in `U`, whatever the shifts of its source and
target. -/
theorem ofDiagram_dot_ne_zero (hx : wordAct (act root) [(1, ())] (-1) = 1) (t t' : ℤ)
    (hm : gen k root (-1) [] (Gen.dot ()) [] ∈ cells k (act root) (Gen.reg leftReg)
      (Gen.dom leftDom) (Gen.cod leftCod) (-1) [(1, ())] [(1, ())])
    (hd : gen k root (-1) [] (Gen.dot ()) [] ∈
      PreCell.homogeneousPart k (KhovanovLaudaTwoCategory.degree C coroot) (t - t')) :
    KhovanovLaudaTwoCategory.ofDiagram k C root coroot hα hx hx t t'
      (gen k root (-1) [] (Gen.dot ()) []) hm hd ≠ 0 := by
  intro e
  rw [ofDiagram_eq_zero_iff] at e
  have h2 := charHom_eq_zero_of_mem_ideal (fun b x y ρ hρ _ hx hy =>
    KhovanovLaudaRelations.khovanovLaudaRel_rankOne C (1 : k) b x y hρ hx hy)
    supported_E supported_E e
  simp [gen, layerVal, Gen.dom, Gen.cod, Gen.dot, act, root, support, val] at h2

omit [Nontrivial k] in
/-- For `sl₂` the shifts of a 1-morphism are not all the same 1-morphism up to isomorphism:
there is no 2-morphism other than zero from `E_x 1_b{t}` to `E_y 1_b{t'}` when the weight `b`
and the difference `t - t'` are odd, since every diagram over an odd weight has even degree. -/
theorem eq_zero_of_odd_sub (x y : List (Letter Unit)) (t t' : ℤ) (b mu : ℤ) (hb : Odd b)
    (ht : Odd (t - t')) (hx : wordAct (act root) x b = mu) (hy : wordAct (act root) y b = mu)
    (η : KhovanovLaudaTwoCategory.ofSequence k C root coroot hα x t b mu hx ⟶
      KhovanovLaudaTwoCategory.ofSequence k C root coroot hα y t' b mu hy) : η = 0 := by
  have key : ∀ m ∈ cells k (act root) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod)
      b x y, proj k (KhovanovLaudaTwoCategory.degree C coroot) (t - t') m = 0 := by
    intro m hm
    induction hm using Submodule.span_induction with
    | mem _ hmem =>
      obtain ⟨d, hdiag, rfl⟩ := hmem
      rw [proj_of_mem (prod_mem_homogeneousPart d), if_neg]
      intro e
      exact (Int.not_even_iff_odd.2 ht) (e ▸ even_layersDeg_of_isDiag C hb hdiag)
    | zero => exact map_zero _
    | add _ _ _ _ ih ih' => rw [map_add, ih, ih', add_zero]
    | smul c _ _ ih => rw [map_smul, ih, smul_zero]
  obtain ⟨m, hm, hd, rfl⟩ := exists_eq_ofDiagram k C root coroot hα hx hy t t' η
  have h1 := proj_of_mem hd (t - t')
  rw [if_pos rfl, key m hm] at h1
  rw [ofDiagram_eq_zero_iff, ← h1]
  exact zero_mem _

/-- For `sl₂` over a ring that is not trivial, `E 1_{-1}{0}` and `E 1_{-1}{1}` are not
isomorphic 1-morphisms of `U`: the grading shift is not invisible. -/
theorem not_nonempty_iso_ofSequence_shift
    (hx : wordAct (act root) [(1, ())] (-1) = 1) :
    ¬Nonempty (KhovanovLaudaTwoCategory.ofSequence k C root coroot hα [(1, ())] 0 (-1) 1 hx ≅
      KhovanovLaudaTwoCategory.ofSequence k C root coroot hα [(1, ())] 1 (-1) 1 hx) := by
  rintro ⟨e⟩
  have h1 : e.hom = 0 :=
    eq_zero_of_odd_sub C hα _ _ 0 1 (-1) 1 ⟨-1, rfl⟩ ⟨-1, rfl⟩ hx hx e.hom
  have h2 := e.hom_inv_id
  rw [h1, zero_comp] at h2
  exact id_ofSequence_ne_zero C hα _ 0 (-1) 1 hx supported_E h2.symm

/-- Nothing is assumed in the tests for `sl₂`: the law `⟨h, α⟩ = a_11` holds for the simple
root `2` and `⟨h, λ⟩ = λ`, whatever the Cartan datum on one colour, as `a_11 = 2`. So the
2-category `U` of `sl₂` exists, and in it the identity 2-morphism of `E 1_{-1}{0}` is not
zero. -/
theorem exists_id_E_ne_zero (hx : wordAct (act root) [(1, ())] (-1) = 1) :
    ∃ hα : ∀ i j, coroot i (root j) = C.cartan i j,
      𝟙 (KhovanovLaudaTwoCategory.ofSequence k C root coroot hα [(1, ())] 0 (-1) 1 hx) ≠ 0 :=
  ⟨fun i j => by rw [show C.cartan i j = 2 from C.cartan_diag ()]; rfl,
    id_ofSequence_ne_zero C _ _ 0 (-1) 1 hx supported_E⟩

/-- The dot of `sl₂` with nothing assumed: the dot on `E 1_{-1}` is a diagram from `E` to `E`, it
is homogeneous of degree `i · i = 2 d`, and its class is a 2-morphism from `E 1_{-1}{2 d}` to
`E 1_{-1}{0}` of the 2-category `U` of `sl₂` that is not zero. -/
theorem exists_ofDiagram_dot_ne_zero (hx : wordAct (act root) [(1, ())] (-1) = 1) :
    ∃ (hα : ∀ i j, coroot i (root j) = C.cartan i j) (hm : _) (hd : _),
      KhovanovLaudaTwoCategory.ofDiagram k C root coroot hα hx hx (2 * C.d ()) 0
        (gen k root (-1) [] (Gen.dot ()) []) hm hd ≠ 0 :=
  ⟨fun i j => by rw [show C.cartan i j = 2 from C.cartan_diag ()]; rfl,
    gen_dot_mem_cells (-1) [] () [],
    mem_homogeneousPart_of_eq
      (gen_mem_homogeneousPart_degree k C root coroot (-1) [] [] (Gen.dot ()))
      (by change 2 * (C.d () : ℤ) = 2 * C.d () - 0; ring),
    ofDiagram_dot_ne_zero C _ hx _ _ _ _⟩

end RankOne

section MoreRelations

variable {I : Type u} {X : Type v} [AddCommGroup X] (k : Type w) [CommRing k]
  (C : CartanDatum I) (α : I → X) (h : I → X →+ ℤ) (hα : ∀ i j, h i (α j) = C.cartan i j)

/-- A combination of diagrams that differs from the empty diagram by the negative of a relator is
the identity 2-morphism in `U`. -/
theorem ofDiagram_eq_id_of_mem {lam mu : X} {x : List (Letter I)}
    (hx : wordAct (act α) x lam = mu) (t : ℤ)
    (m ρ : PreCell k (Letter I) (Gen I X (LeftGen I X)))
    (hρ : ρ ∈ khovanovLaudaRel k α h C lam x x) (he : m - 1 = ρ ∨ m - 1 = -ρ)
    (hm : m ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) lam x x)
    (hd : m ∈ PreCell.homogeneousPart k (KhovanovLaudaTwoCategory.degree C h) (t - t)) :
    KhovanovLaudaTwoCategory.ofDiagram k C α h hα hx hx t t m hm hd =
      𝟙 (KhovanovLaudaTwoCategory.ofSequence k C α h hα x t lam mu hx) := by
  rw [id_ofSequence_eq_ofDiagram k C α h hα hx t
    (one_mem_cells (k := k) (act := act α) (reg := Gen.reg leftReg) (dom := Gen.dom leftDom)
      (cod := Gen.cod leftCod) lam x)
    (mem_homogeneousPart_of_eq one_mem_homogeneousPart (sub_self t).symm),
    ofDiagram_eq_ofDiagram_iff]
  have h1 := mem_ideal_of_mem hρ
    (KhovanovLaudaRelations.khovanovLaudaRel_subset_cells k α h C lam x x hρ)
  rcases he with e | e
  · rwa [e]
  · rw [e]
    exact neg_mem h1

/-- The nilHecke dot slides on `E_i E_i 1_λ`: `y₁ ; ψ - ψ ; y₂` and `ψ ; y₁ - y₂ ; ψ` are both
the identity 2-morphism. -/
theorem ofDiagram_dot_cross (i : I) (lam mu : X)
    (hx : wordAct (act α) [(1, i), (1, i)] lam = mu) (t : ℤ)
    (hm : gen k α lam [] (Gen.dot i) [(1, i)] * gen k α lam [] (Gen.cross i i) [] -
        gen k α lam [] (Gen.cross i i) [] * gen k α lam [(1, i)] (Gen.dot i) [] ∈
      cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) lam
        [(1, i), (1, i)] [(1, i), (1, i)])
    (hd : gen k α lam [] (Gen.dot i) [(1, i)] * gen k α lam [] (Gen.cross i i) [] -
        gen k α lam [] (Gen.cross i i) [] * gen k α lam [(1, i)] (Gen.dot i) [] ∈
      PreCell.homogeneousPart k (KhovanovLaudaTwoCategory.degree C h) (t - t))
    (hm' : gen k α lam [] (Gen.cross i i) [] * gen k α lam [] (Gen.dot i) [(1, i)] -
        gen k α lam [(1, i)] (Gen.dot i) [] * gen k α lam [] (Gen.cross i i) [] ∈
      cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) lam
        [(1, i), (1, i)] [(1, i), (1, i)])
    (hd' : gen k α lam [] (Gen.cross i i) [] * gen k α lam [] (Gen.dot i) [(1, i)] -
        gen k α lam [(1, i)] (Gen.dot i) [] * gen k α lam [] (Gen.cross i i) [] ∈
      PreCell.homogeneousPart k (KhovanovLaudaTwoCategory.degree C h) (t - t)) :
    KhovanovLaudaTwoCategory.ofDiagram k C α h hα hx hx t t _ hm hd =
        𝟙 (KhovanovLaudaTwoCategory.ofSequence k C α h hα [(1, i), (1, i)] t lam mu hx) ∧
      KhovanovLaudaTwoCategory.ofDiagram k C α h hα hx hx t t _ hm' hd' =
        𝟙 (KhovanovLaudaTwoCategory.ofSequence k C α h hα [(1, i), (1, i)] t lam mu hx) :=
  ⟨ofDiagram_eq_id_of_mem k C α h hα hx t _ _
      (KhovanovLaudaRelations.nilHecke_mem k α h C hα lam i).1 (Or.inl rfl) hm hd,
    ofDiagram_eq_id_of_mem k C α h hα hx t _ _
      (KhovanovLaudaRelations.nilHecke_mem k α h C hα lam i).2.1 (Or.inr (by abel)) hm' hd'⟩

/-- For colours `i ≠ j` a dot passes through a crossing: `y₁ ; ψ = ψ ; y₂` on `E_i E_j 1_λ`. -/
theorem ofDiagram_dot_cross_of_ne (i j : I) (hij : i ≠ j) (lam mu : X)
    (hx : wordAct (act α) [(1, i), (1, j)] lam = mu)
    (hy : wordAct (act α) [(1, j), (1, i)] lam = mu) (t t' : ℤ)
    (hm : gen k α lam [] (Gen.dot i) [(1, j)] * gen k α lam [] (Gen.cross i j) [] ∈
      cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) lam
        [(1, i), (1, j)] [(1, j), (1, i)])
    (hd : gen k α lam [] (Gen.dot i) [(1, j)] * gen k α lam [] (Gen.cross i j) [] ∈
      PreCell.homogeneousPart k (KhovanovLaudaTwoCategory.degree C h) (t - t'))
    (hm' : gen k α lam [] (Gen.cross i j) [] * gen k α lam [(1, j)] (Gen.dot i) [] ∈
      cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) lam
        [(1, i), (1, j)] [(1, j), (1, i)])
    (hd' : gen k α lam [] (Gen.cross i j) [] * gen k α lam [(1, j)] (Gen.dot i) [] ∈
      PreCell.homogeneousPart k (KhovanovLaudaTwoCategory.degree C h) (t - t')) :
    KhovanovLaudaTwoCategory.ofDiagram k C α h hα hx hy t t' _ hm hd =
      KhovanovLaudaTwoCategory.ofDiagram k C α h hα hx hy t t' _ hm' hd' := by
  rw [ofDiagram_eq_ofDiagram_iff]
  exact mem_ideal_of_mem (And.intro hα <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
    Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
    Or.inr <| Or.inr <| Or.inl ⟨i, j, hij, rfl, rfl, rfl⟩) (sub_mem hm hm')

/-- The double crossing of `E_i E_j 1_λ` for orthogonal colours `i ≠ j` is the identity
2-morphism, with the sign plus. -/
theorem ofDiagram_cross_cross_of_cartan_eq_zero (i j : I) (hij : i ≠ j)
    (h0 : C.cartan i j = 0) (lam mu : X)
    (hx : wordAct (act α) [(1, i), (1, j)] lam = mu) (t : ℤ)
    (hm : gen k α lam [] (Gen.cross i j) [] * gen k α lam [] (Gen.cross j i) [] ∈
      cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) lam
        [(1, i), (1, j)] [(1, i), (1, j)])
    (hd : gen k α lam [] (Gen.cross i j) [] * gen k α lam [] (Gen.cross j i) [] ∈
      PreCell.homogeneousPart k (KhovanovLaudaTwoCategory.degree C h) (t - t)) :
    KhovanovLaudaTwoCategory.ofDiagram k C α h hα hx hx t t _ hm hd =
      𝟙 (KhovanovLaudaTwoCategory.ofSequence k C α h hα [(1, i), (1, j)] t lam mu hx) :=
  ofDiagram_eq_id_of_mem k C α h hα hx t _ _
    (And.intro hα <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
      Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
      Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨i, j, hij, h0, rfl, rfl, rfl⟩)
    (Or.inl rfl) hm hd

/-- The double crossing of `E_i E_j 1_λ` for colours `i ≠ j` with `a_ij ≠ 0` is
`Q_ij(y₁, y₂) = y₁ ^ (-a_ij) + y₂ ^ (-a_ji)`. -/
theorem ofDiagram_cross_cross_of_cartan_ne_zero (i j : I) (hij : i ≠ j)
    (h0 : C.cartan i j ≠ 0) (lam mu : X)
    (hx : wordAct (act α) [(1, i), (1, j)] lam = mu) (t t' : ℤ)
    (hm : gen k α lam [] (Gen.cross i j) [] * gen k α lam [] (Gen.cross j i) [] ∈
      cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) lam
        [(1, i), (1, j)] [(1, i), (1, j)])
    (hd : gen k α lam [] (Gen.cross i j) [] * gen k α lam [] (Gen.cross j i) [] ∈
      PreCell.homogeneousPart k (KhovanovLaudaTwoCategory.degree C h) (t - t'))
    (hm' : gen k α lam [] (Gen.dot i) [(1, j)] ^ (-C.cartan i j).toNat +
        gen k α lam [(1, i)] (Gen.dot j) [] ^ (-C.cartan j i).toNat ∈
      cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) lam
        [(1, i), (1, j)] [(1, i), (1, j)])
    (hd' : gen k α lam [] (Gen.dot i) [(1, j)] ^ (-C.cartan i j).toNat +
        gen k α lam [(1, i)] (Gen.dot j) [] ^ (-C.cartan j i).toNat ∈
      PreCell.homogeneousPart k (KhovanovLaudaTwoCategory.degree C h) (t - t')) :
    KhovanovLaudaTwoCategory.ofDiagram k C α h hα hx hx t t' _ hm hd =
      KhovanovLaudaTwoCategory.ofDiagram k C α h hα hx hx t t' _ hm' hd' := by
  rw [ofDiagram_eq_ofDiagram_iff]
  exact mem_ideal_of_mem (And.intro hα <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
    Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
    Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
    Or.inl ⟨i, j, hij, h0, rfl, rfl, rfl⟩) (sub_mem hm hm')

/-- The braid relation on `E_i E_j E_i 1_λ` for `i ≠ j` with `a_ij ≠ 0`: the crossing that starts
on the left minus the one that starts on the right is `∑ y₁ ^ a ; y₃ ^ b` over
`a + b = -a_ij - 1`. -/
theorem ofDiagram_braid (i j : I) (hij : i ≠ j) (h0 : C.cartan i j ≠ 0) (lam mu : X)
    (hx : wordAct (act α) [(1, i), (1, j), (1, i)] lam = mu) (t t' : ℤ)
    (L R S : PreCell k (Letter I) (Gen I X (LeftGen I X)))
    (hL : L = gen k α lam [] (Gen.cross i j) [(1, i)] * gen k α lam [(1, j)] (Gen.cross i i) [] *
      gen k α lam [] (Gen.cross j i) [(1, i)])
    (hR : R = gen k α lam [(1, i)] (Gen.cross j i) [] * gen k α lam [] (Gen.cross i i) [(1, j)] *
      gen k α lam [(1, i)] (Gen.cross i j) [])
    (hS : S = ∑ a ∈ Finset.range (-C.cartan i j).toNat,
      gen k α lam [] (Gen.dot i) [(1, j), (1, i)] ^ a *
        gen k α lam [(1, i), (1, j)] (Gen.dot i) [] ^ ((-C.cartan i j).toNat - 1 - a))
    (hm : L - R ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) lam
      [(1, i), (1, j), (1, i)] [(1, i), (1, j), (1, i)])
    (hd : L - R ∈ PreCell.homogeneousPart k (KhovanovLaudaTwoCategory.degree C h) (t - t'))
    (hm' : S ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) lam
      [(1, i), (1, j), (1, i)] [(1, i), (1, j), (1, i)])
    (hd' : S ∈ PreCell.homogeneousPart k (KhovanovLaudaTwoCategory.degree C h) (t - t')) :
    KhovanovLaudaTwoCategory.ofDiagram k C α h hα hx hx t t' (L - R) hm hd =
      KhovanovLaudaTwoCategory.ofDiagram k C α h hα hx hx t t' S hm' hd' := by
  subst hL hR hS
  rw [ofDiagram_eq_ofDiagram_iff]
  exact mem_ideal_of_mem (And.intro hα <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
    Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
    Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
    Or.inr ⟨i, j, hij, h0, rfl, rfl, rfl⟩) (sub_mem hm hm')

/-- The curls on `E_i 1_λ`: the one with a clockwise loop is minus the identity when
`⟨h_i, λ⟩ = 0`, and the one with a counterclockwise loop is the identity when
`⟨h_i, λ⟩ = -2`. -/
theorem ofDiagram_curl (i : I) (lam mu : X) (hx : wordAct (act α) [(1, i)] lam = mu) (t : ℤ)
    (P Q : PreCell k (Letter I) (Gen I X (LeftGen I X)))
    (hP : P = gen k α lam [(1, i)] (Gen.lunit i) [] * gen k α lam [] (Gen.cross i i) [(-1, i)] *
      gen k α lam [(1, i)] (Gen.counit i) [])
    (hQ : Q = gen k α lam [] (Gen.unit i) [(1, i)] * gen k α lam [(-1, i)] (Gen.cross i i) [] *
      gen k α lam [] (Gen.lcounit i) [(1, i)])
    (hm : -P ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) lam
      [(1, i)] [(1, i)])
    (hd : -P ∈ PreCell.homogeneousPart k (KhovanovLaudaTwoCategory.degree C h) (t - t))
    (hm' : Q ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) lam
      [(1, i)] [(1, i)])
    (hd' : Q ∈ PreCell.homogeneousPart k (KhovanovLaudaTwoCategory.degree C h) (t - t)) :
    (h i lam = 0 → KhovanovLaudaTwoCategory.ofDiagram k C α h hα hx hx t t (-P) hm hd =
        𝟙 (KhovanovLaudaTwoCategory.ofSequence k C α h hα [(1, i)] t lam mu hx)) ∧
      (h i lam = -2 → KhovanovLaudaTwoCategory.ofDiagram k C α h hα hx hx t t Q hm' hd' =
        𝟙 (KhovanovLaudaTwoCategory.ofSequence k C α h hα [(1, i)] t lam mu hx)) := by
  subst hP hQ
  exact ⟨fun hl => ofDiagram_eq_id_of_mem k C α h hα hx t _ _
      (KhovanovLaudaRelations.curl_cw_add_one_mem k α h C hα lam i hl) (Or.inr (by abel)) hm hd,
    fun hl => ofDiagram_eq_id_of_mem k C α h hα hx t _ _
      (KhovanovLaudaRelations.curl_ccw_sub_one_mem k α h C hα lam i hl) (Or.inl rfl) hm' hd'⟩

/-- The decomposition of `E_i F_i 1_λ` for `⟨h_i, λ⟩ = 1`: the cap followed by the cup minus
`σ ; σ'` is the identity 2-morphism. -/
theorem ofDiagram_decomp_EF (i : I) (lam mu : X) (hl : h i lam = 1)
    (hx : wordAct (act α) [(1, i), (-1, i)] lam = mu) (t : ℤ)
    (hm : gen k α lam [] (Gen.counit i) [] * gen k α lam [] (Gen.lunit i) [] -
        sigma k α lam i i * sigma' k α lam i i ∈
      cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) lam
        [(1, i), (-1, i)] [(1, i), (-1, i)])
    (hd : gen k α lam [] (Gen.counit i) [] * gen k α lam [] (Gen.lunit i) [] -
        sigma k α lam i i * sigma' k α lam i i ∈
      PreCell.homogeneousPart k (KhovanovLaudaTwoCategory.degree C h) (t - t)) :
    KhovanovLaudaTwoCategory.ofDiagram k C α h hα hx hx t t _ hm hd =
      𝟙 (KhovanovLaudaTwoCategory.ofSequence k C α h hα [(1, i), (-1, i)] t lam mu hx) :=
  ofDiagram_eq_id_of_mem k C α h hα hx t _ _
    (KhovanovLaudaRelations.decomp_EF_mem_of_eq_one k α h C hα lam i hl) (Or.inr (by abel)) hm hd

/-- The decomposition of `F_i E_i 1_λ` for `⟨h_i, λ⟩ = -1`: the cap followed by the cup minus
`σ' ; σ` is the identity 2-morphism. -/
theorem ofDiagram_decomp_FE (i : I) (lam mu : X) (hl : h i lam = -1)
    (hx : wordAct (act α) [(-1, i), (1, i)] lam = mu) (t : ℤ)
    (hm : gen k α lam [] (Gen.lcounit i) [] * gen k α lam [] (Gen.unit i) [] -
        sigma' k α lam i i * sigma k α lam i i ∈
      cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) lam
        [(-1, i), (1, i)] [(-1, i), (1, i)])
    (hd : gen k α lam [] (Gen.lcounit i) [] * gen k α lam [] (Gen.unit i) [] -
        sigma' k α lam i i * sigma k α lam i i ∈
      PreCell.homogeneousPart k (KhovanovLaudaTwoCategory.degree C h) (t - t)) :
    KhovanovLaudaTwoCategory.ofDiagram k C α h hα hx hx t t _ hm hd =
      𝟙 (KhovanovLaudaTwoCategory.ofSequence k C α h hα [(-1, i), (1, i)] t lam mu hx) :=
  ofDiagram_eq_id_of_mem k C α h hα hx t _ _
    (KhovanovLaudaRelations.decomp_FE_mem_of_eq_neg_one k α h C hα lam i hl) (Or.inr (by abel))
    hm hd

/-- Cyclicity of dots: the two rotations of a dot are the same 2-morphism of `F_i 1_λ`. -/
theorem ofDiagram_cyclic_dot (i : I) (lam mu : X) (hx : wordAct (act α) [(-1, i)] lam = mu)
    (t t' : ℤ)
    (hm : gen k α lam [] (Gen.unit i) [(-1, i)] * gen k α lam [(-1, i)] (Gen.dot i) [(-1, i)] *
        gen k α lam [(-1, i)] (Gen.counit i) [] ∈
      cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) lam
        [(-1, i)] [(-1, i)])
    (hd : gen k α lam [] (Gen.unit i) [(-1, i)] * gen k α lam [(-1, i)] (Gen.dot i) [(-1, i)] *
        gen k α lam [(-1, i)] (Gen.counit i) [] ∈
      PreCell.homogeneousPart k (KhovanovLaudaTwoCategory.degree C h) (t - t'))
    (hm' : gen k α lam [(-1, i)] (Gen.lunit i) [] *
        gen k α lam [(-1, i)] (Gen.dot i) [(-1, i)] *
        gen k α lam [] (Gen.lcounit i) [(-1, i)] ∈
      cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) lam
        [(-1, i)] [(-1, i)])
    (hd' : gen k α lam [(-1, i)] (Gen.lunit i) [] *
        gen k α lam [(-1, i)] (Gen.dot i) [(-1, i)] *
        gen k α lam [] (Gen.lcounit i) [(-1, i)] ∈
      PreCell.homogeneousPart k (KhovanovLaudaTwoCategory.degree C h) (t - t')) :
    KhovanovLaudaTwoCategory.ofDiagram k C α h hα hx hx t t' _ hm hd =
      KhovanovLaudaTwoCategory.ofDiagram k C α h hα hx hx t t' _ hm' hd' := by
  rw [ofDiagram_eq_ofDiagram_iff]
  exact mem_ideal_of_mem (And.intro hα <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
    Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
    Or.inl ⟨i, rfl, rfl, rfl⟩) (sub_mem hm hm')

end MoreRelations

section Signs

/-- For `sl₂` over the integers no non-zero multiple of an identity 2-morphism of `U` is zero,
on any signed sequence and in any weight. So a relation with an identity on one side, as the dot
slide, the curl and the decompositions, does not also hold with the opposite sign. -/
theorem sl2_zsmul_id_ne_zero (C : CartanDatum (Fin 1))
    (hα : ∀ i j, FixedPoint.coroot i (FixedPoint.root j) = C.cartan i j)
    (x : List (Letter (Fin 1))) (t lam mu : ℤ)
    (hx : wordAct (act FixedPoint.root) x lam = mu) (m : ℤ) (hm : m ≠ 0) :
    m • 𝟙 (KhovanovLaudaTwoCategory.ofSequence ℤ C FixedPoint.root FixedPoint.coroot hα x t lam mu
      hx) ≠ 0 := by
  intro e
  have h1 := one_mem_cells (k := ℤ) (act := act FixedPoint.root) (reg := Gen.reg leftReg)
    (dom := Gen.dom leftDom) (cod := Gen.cod leftCod) lam x
  have hs : m • (1 : PreCell ℤ (Letter (Fin 1)) (Gen (Fin 1) ℤ (LeftGen (Fin 1) ℤ))) + 0 ∈
      PreCell.homogeneousPart ℤ (KhovanovLaudaTwoCategory.degree C FixedPoint.coroot) (t - t) :=
    add_mem (Submodule.smul_mem _ m
      (mem_homogeneousPart_of_eq one_mem_homogeneousPart (sub_self t).symm)) (zero_mem _)
  have h2 := ofDiagram_smul_add ℤ C FixedPoint.root FixedPoint.coroot hα hx hx t t m 1 0 h1
    (mem_homogeneousPart_of_eq one_mem_homogeneousPart (sub_self t).symm) (zero_mem _)
    (zero_mem _) (add_mem (Submodule.smul_mem _ m h1) (zero_mem _)) hs
  rw [← id_ofSequence_eq_ofDiagram ℤ C FixedPoint.root FixedPoint.coroot hα hx t,
    (ofDiagram_eq_zero_iff ℤ C FixedPoint.root FixedPoint.coroot hα hx hx t t 0 (zero_mem _)
      (zero_mem _)).2 (zero_mem _)] at h2
  have h4 : KhovanovLaudaTwoCategory.ofDiagram ℤ C FixedPoint.root FixedPoint.coroot hα hx hx t t
      _ (add_mem (Submodule.smul_mem _ m h1) (zero_mem _)) hs = 0 := by
    rw [h2, add_zero]
    exact (int_smul_eq_zsmul _ m _).trans e
  have h3 := (ofDiagram_eq_zero_iff ℤ C FixedPoint.root FixedPoint.coroot hα hx hx t t _ _ _).1 h4
  rw [add_zero] at h3
  refine FixedPoint.smul_one_notMem_rel_U ℤ ℚ lam x (r := m) (by simpa using hm) ?_
  have hQ : standardDatum ℤ C = fun _ _ => 0 := funext fun i => funext fun j => by
    rw [Subsingleton.elim j i, StandardDatumTest.standardDatum_self]
  have hrel : khovanovLaudaRel ℤ FixedPoint.root FixedPoint.coroot C = fun lam x y =>
      coreRel ℤ FixedPoint.root (fun _ _ => 0) lam x y ∪
        extendedRel ℤ FixedPoint.root FixedPoint.coroot (fun _ _ => 1) lam x y := by
    funext lam x y
    rw [KhovanovLaudaRelations.khovanovLaudaRel_eq_coreRel_union_extendedRel ℤ FixedPoint.root
      FixedPoint.coroot C hα, hQ]
  rwa [hrel] at h3

/-- The dot slide of `sl₂` over `ℤ` with nothing assumed: on `E E 1_λ` the combination
`y₁ ; ψ - ψ ; y₂` is a 2-morphism of degree zero, it is the identity, and it is not minus the
identity. -/
theorem sl2_dot_cross_ne_neg_id (C : CartanDatum (Fin 1))
    (hα : ∀ i j, FixedPoint.coroot i (FixedPoint.root j) = C.cartan i j) (lam mu t : ℤ)
    (hx : wordAct (act FixedPoint.root) [(1, 0), (1, 0)] lam = mu) :
    ∃ hm hd,
      KhovanovLaudaTwoCategory.ofDiagram ℤ C FixedPoint.root FixedPoint.coroot hα hx hx t t
          (gen ℤ FixedPoint.root lam [] (Gen.dot 0) [(1, 0)] *
              gen ℤ FixedPoint.root lam [] (Gen.cross 0 0) [] -
            gen ℤ FixedPoint.root lam [] (Gen.cross 0 0) [] *
              gen ℤ FixedPoint.root lam [(1, 0)] (Gen.dot 0) []) hm hd =
        𝟙 _ ∧
      KhovanovLaudaTwoCategory.ofDiagram ℤ C FixedPoint.root FixedPoint.coroot hα hx hx t t
          (gen ℤ FixedPoint.root lam [] (Gen.dot 0) [(1, 0)] *
              gen ℤ FixedPoint.root lam [] (Gen.cross 0 0) [] -
            gen ℤ FixedPoint.root lam [] (Gen.cross 0 0) [] *
              gen ℤ FixedPoint.root lam [(1, 0)] (Gen.dot 0) []) hm hd ≠
        -𝟙 (KhovanovLaudaTwoCategory.ofSequence ℤ C FixedPoint.root FixedPoint.coroot hα
          [(1, 0), (1, 0)] t lam mu hx) := by
  have e : ∀ u v, (2 * (C.d 0 : ℤ) + -((C.d 0 : ℤ) * C.cartan 0 0) = u) → u = v - v := by
    intro u v hu
    rw [← hu, C.cartan_diag]
    ring
  refine ⟨sub_mem (mul_mem_cells (gen_dot_mem_cells lam [] 0 [(1, 0)])
      (gen_cross_mem_cells lam [] 0 0 [])) (mul_mem_cells (gen_cross_mem_cells lam [] 0 0 [])
      (gen_dot_mem_cells lam [(1, 0)] 0 [])),
    sub_mem
      (mem_homogeneousPart_of_eq (mul_mem_homogeneousPart
        (gen_dot_mem_homogeneousPart C _ _ lam [] 0 [(1, 0)])
        (gen_cross_mem_homogeneousPart C _ _ lam [] 0 0 [])) (e _ t rfl))
      (mem_homogeneousPart_of_eq (mul_mem_homogeneousPart
        (gen_cross_mem_homogeneousPart C _ _ lam [] 0 0 [])
        (gen_dot_mem_homogeneousPart C _ _ lam [(1, 0)] 0 [])) (e _ t (add_comm _ _))), ?_⟩
  refine (fun h1 => ⟨h1, fun h2 => ?_⟩) (ofDiagram_eq_id_of_mem ℤ C _ _ hα hx t _ _
    (KhovanovLaudaRelations.nilHecke_mem ℤ _ _ C hα lam 0).1 (Or.inl rfl) _ _)
  refine sl2_zsmul_id_ne_zero C hα [(1, 0), (1, 0)] t lam mu hx 2 two_ne_zero
    ((int_smul_eq_zsmul _ 2 _).trans ?_)
  rw [two_zsmul]
  exact eq_neg_iff_add_eq_zero.1 (h1.symm.trans h2)

/-- The decomposition of `E F 1_1` for `sl₂` over `ℤ` with nothing assumed: the cap followed by
the cup minus `σ ; σ'` is a 2-morphism of degree zero, it is the identity, and it is not minus
the identity. -/
theorem sl2_decomp_EF_ne_neg_id (C : CartanDatum (Fin 1))
    (hα : ∀ i j, FixedPoint.coroot i (FixedPoint.root j) = C.cartan i j) (mu t : ℤ)
    (hx : wordAct (act FixedPoint.root) [(1, 0), (-1, 0)] 1 = mu) :
    ∃ hm hd,
      KhovanovLaudaTwoCategory.ofDiagram ℤ C FixedPoint.root FixedPoint.coroot hα hx hx t t
          (gen ℤ FixedPoint.root 1 [] (Gen.counit 0) [] *
              gen ℤ FixedPoint.root 1 [] (Gen.lunit 0) [] -
            sigma ℤ FixedPoint.root 1 0 0 * sigma' ℤ FixedPoint.root 1 0 0) hm hd =
        𝟙 _ ∧
      KhovanovLaudaTwoCategory.ofDiagram ℤ C FixedPoint.root FixedPoint.coroot hα hx hx t t
          (gen ℤ FixedPoint.root 1 [] (Gen.counit 0) [] *
              gen ℤ FixedPoint.root 1 [] (Gen.lunit 0) [] -
            sigma ℤ FixedPoint.root 1 0 0 * sigma' ℤ FixedPoint.root 1 0 0) hm hd ≠
        -𝟙 (KhovanovLaudaTwoCategory.ofSequence ℤ C FixedPoint.root FixedPoint.coroot hα
          [(1, 0), (-1, 0)] t 1 mu hx) := by
  refine ⟨sub_mem (mul_mem_cells (gen_counit_mem_cells 1 [] 0 [])
      (gen_lunit_mem_cells 1 [] 0 [])) (mul_mem_cells (sigma_mem_cells 1 0 0)
      (sigma'_mem_cells 1 0 0)),
    sub_mem
      (mem_homogeneousPart_of_eq (mul_mem_homogeneousPart
        (gen_counit_mem_homogeneousPart C _ _ 1 [] 0 [])
        (gen_lunit_mem_homogeneousPart 1 [] 0 [])) (by simp))
      (mem_homogeneousPart_of_eq (mul_mem_homogeneousPart
        (sigma_mem_homogeneousPart _ hα 1 0 0) (sigma'_mem_homogeneousPart hα 1 0 0))
        (by simp)), ?_⟩
  refine (fun h1 => ⟨h1, fun h2 => ?_⟩) (ofDiagram_eq_id_of_mem ℤ C _ _ hα hx t _ _
    (KhovanovLaudaRelations.decomp_EF_mem_of_eq_one ℤ _ _ C hα 1 0 rfl) (Or.inr (by abel)) _ _)
  refine sl2_zsmul_id_ne_zero C hα [(1, 0), (-1, 0)] t 1 mu hx 2 two_ne_zero
    ((int_smul_eq_zsmul _ 2 _).trans ?_)
  rw [two_zsmul]
  exact eq_neg_iff_add_eq_zero.1 (h1.symm.trans h2)

/-- For `sl₃` over `ℚ` the difference `y₁ - y₂` of the dots on the two strands of `E_i E_j 1_λ`
is not zero in `U`, so the double crossing `y₁ + y₂` is neither `2 y₁` nor `2 y₂`. -/
theorem sl3_dot_sub_dot_notMem :
    gen ℚ StandardRep.root (0, -1) [] (Gen.dot false) [(1, true)] -
        gen ℚ StandardRep.root (0, -1) [(1, false)] (Gen.dot true) [] ∉
      ideal ℚ (act StandardRep.root) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod)
        (khovanovLaudaRel ℚ StandardRep.root StandardRep.coroot StandardRep.cartanDatum) (0, -1)
        [(1, false), (1, true)] [(1, false), (1, true)] := by
  intro h0
  have hQ : standardDatum ℚ StandardRep.cartanDatum = StandardRep.Q 1 1 := by
    funext i j
    cases i <;> cases j <;>
      simp [standardDatum, StandardRep.Q, StandardRep.cartanDatum]
  have hrel : khovanovLaudaRel ℚ StandardRep.root StandardRep.coroot StandardRep.cartanDatum =
      fun lam x y => coreRel ℚ StandardRep.root (StandardRep.Q 1 1) lam x y ∪
        extendedRel ℚ StandardRep.root StandardRep.coroot (fun _ _ => 1) lam x y := by
    funext lam x y
    rw [KhovanovLaudaRelations.khovanovLaudaRel_eq_coreRel_union_extendedRel ℚ StandardRep.root
      StandardRep.coroot StandardRep.cartanDatum StandardRep.coroot_root, hQ]
  rw [hrel] at h0
  have hR := subst_imgUA_mem_rel_of_cartanDatum StandardRep.cartanDatum StandardRep.root
    StandardRep.coroot StandardRep.coroot_root ℚ (StandardRep.Q 1 1) (StandardRep.Q_self _ _)
    (StandardRep.Q_symm _ _) (StandardRep.Q_homogeneous _ _) (fun _ _ => 1)
    (fun i j hij => by
      have := StandardRep.coeff_Q (k := ℚ) 1 1 i j hij
      simpa using this)
    (fun _ => rfl) (fun _ _ => 1) (fun _ _ _ => by simp)
  have h1 := subst_mem_ideal (imgUA_mem_cells ℚ StandardRep.root StandardRep.coroot
    (fun _ _ => 1)) hR h0
  rw [map_sub, subst_imgUA_gen_dot, subst_imgUA_gen_dot] at h1
  have hs : Supported (act StandardRep.root) StandardRep.support ((0, -1) : ℤ × ℤ)
      [(1, false), (1, true)] := by
    simp [act, StandardRep.root, StandardRep.support]
  have h2 := charHom_eq_zero_of_mem_ideal
    (StandardRep.charHom_A (1 : ℚ) 1 (fun i => if i then -1 else 1) (by simp)) hs hs h1
  simp [gen, layerVal, Gen.dom, Gen.cod, Gen.dot, act, StandardRep.root, StandardRep.support,
    StandardRep.val] at h2

/-- For `sl₂ × sl₂` over `ℚ` the double crossing of the two colours is not minus the identity:
`ψ ; ψ + 1` is not zero in `U`. -/
theorem sl2Sl2_cross_cross_add_one_notMem (C : CartanDatum Bool)
    (hC : C.cartan false true = 0) :
    gen ℚ TwoColour.root (-1, -1) [] (Gen.cross false true) [] *
          gen ℚ TwoColour.root (-1, -1) [] (Gen.cross true false) [] + 1 ∉
      ideal ℚ (act TwoColour.root) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod)
        (khovanovLaudaRel ℚ TwoColour.root TwoColour.coroot C) (-1, -1)
        [(1, false), (1, true)] [(1, false), (1, true)] := by
  intro h0
  have hs : Supported (act TwoColour.root) TwoColour.support ((-1, -1) : ℤ × ℤ)
      [(1, false), (1, true)] := by
    simp [act, TwoColour.root, TwoColour.support]
  have h2 := charHom_eq_zero_of_mem_ideal
    (fun b x y ρ hρ _ hx hy => KhovanovLaudaRelations.khovanovLaudaRel_twoColour C hC
      (fun _ => (0 : ℚ)) (fun _ _ => 1) (one_mul 1) b x y hρ hx hy) hs hs h0
  simp [gen, layerVal, Gen.dom, Gen.cod, Gen.cross, act, TwoColour.root, TwoColour.support,
    TwoColour.val] at h2

end Signs

end KhovanovLaudaTwoCategorySanity

end KacMoody
