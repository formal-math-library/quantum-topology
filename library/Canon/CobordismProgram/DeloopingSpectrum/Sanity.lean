import Canon.CobordismProgram.DeloopingSpectrum
import Canon.CobordismProgram.SpectrumRealisation.Sanity
import Canon.Lemmas.CobordismProgram.DeloopingSpectrum.SphereSlices
import Mathlib.CategoryTheory.Limits.Types.Pushouts
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Tests of the spectrum of a Γ-space

* A constant Γ-space, empty or not, has points as levels.
* When the value at `⟨0⟩` is a point, the zeroth level is the value at `⟨1⟩`, naturally, and the
  first is the bar construction, with the value at `⟨k⟩` in degree `k`.
* For the Γ-space of the pointed sets `⟨m⟩` themselves the levels are the spheres `S^n`, with
  `k^n + 1` simplices in degree `k`, and the structure maps keep the slices apart and are onto
  at every stage, also after realisation.  Each level is the suspension of the one before,
  collapsing exactly `∗ × Δ[1] ∪ S^n × ∂Δ[1]`, and after realisation the structure map is the
  quotient map onto the suspension.
* The spectrum of the maps out of `⟨m⟩` is levelwise the product of `m` sphere spectra.
* The levels after the zeroth have one vertex, for every Γ-space.
* When the value at `⟨0⟩` is a point, every level is the value at the sphere, with the slice maps
  as structure maps; the zeroth space of the sphere spectrum is two points, and the loop of the
  one that is not the base point is not constant.
-/

namespace CobordismProgram

namespace DeloopingSpectrumSanity

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat

/-- A level of the spectrum of a constant Γ-space has a single simplex in each degree: the base
point, also when the constant is empty. -/
theorem nonempty_unique_deloopingLevel_const (K : SSet.{0}) (n : ℕ) (k : SimplexCategoryᵒᵖ) :
    Nonempty (Unique (((deloopingSpectrumSSet ((Functor.const SegalGamma).obj K)).X n).obj k)) := by
  refine ⟨⟨⟨Quot.mk _ none⟩, ?_⟩⟩
  intro x
  obtain ⟨_ | a⟩ := x
  · rfl
  · exact Quot.sound ⟨rfl, a, rfl⟩

variable {A B : SegalGamma ⥤ SSet.{0}}

/-- When `A⟨0⟩` has one simplex in a degree, nothing is lost and nothing added in that degree. -/
noncomputable def reducedEquiv (p : SegalGamma × SimplexCategoryᵒᵖ)
    (h : Unique ((A.obj (0 : ℕ)).obj p.2)) :
    (reducedSimplices A).obj p ≃ (A.obj p.1).obj p.2 where
  toFun := Quot.lift (fun a => a.elim ((A.map (fromZero p.1)).app p.2 h.default) id) (by
    rintro _ _ ⟨rfl, x, rfl⟩
    exact congrArg ((A.map (fromZero p.1)).app p.2) (h.uniq x))
  invFun a := Quot.mk _ (some a)
  left_inv := by
    rintro ⟨_ | a⟩
    · exact Quot.sound ⟨rfl, h.default, rfl⟩
    · rfl
  right_inv _ := rfl

/-- When `A⟨0⟩` is a point, the zeroth level is the value at `⟨1⟩`. -/
noncomputable def levelZeroIso (h : ∀ k, Unique ((A.obj (0 : ℕ)).obj k)) :
    deloopingLevel A 0 ≅ A.obj ((1 : ℕ) : SegalGamma) :=
  NatIso.ofComponents (fun k => (reducedEquiv (((1 : ℕ) : SegalGamma), k) (h k)).toIso)
    fun {k l} θ => by
      refine ConcreteCategory.hom_ext _ _ ?_
      rintro ⟨_ | a⟩
      · change (A.map (fromZero ((1 : ℕ) : SegalGamma))).app l (h l).default =
          (A.obj ((1 : ℕ) : SegalGamma)).map θ
            ((A.map (fromZero ((1 : ℕ) : SegalGamma))).app k (h k).default)
        refine Eq.trans ?_ (NatTrans.naturality_apply (A.map (fromZero _)) θ _)
        exact congrArg _ ((h l).uniq _).symm
      · change (A.obj ((1 : ℕ) : SegalGamma)).map θ
          ((A.map (CategoryStruct.id (obj := SegalGamma) (1 : ℕ))).app k a) =
          (A.obj ((1 : ℕ) : SegalGamma)).map θ a
        rw [A.map_id]
        rfl

/-- The zeroth level of a Γ-space that is a point at `⟨0⟩` is its value at `⟨1⟩`. -/
theorem nonempty_levelZeroIso (h : ∀ k, Unique ((A.obj (0 : ℕ)).obj k)) :
    Nonempty ((deloopingSpectrumSSet A).X 0 ≅ A.obj ((1 : ℕ) : SegalGamma)) :=
  ⟨levelZeroIso h⟩

/-- On the zeroth level a map of Γ-spaces acts by its component at `⟨1⟩`. -/
theorem levelZeroIso_natural (hB : ∀ k, Unique ((B.obj (0 : ℕ)).obj k)) (g : A ⟶ B)
    (k : SimplexCategoryᵒᵖ)
    (a : (A.obj ((1 : ℕ) : SegalGamma)).obj k) :
    (levelZeroIso hB).hom.app k
        (((deloopingSpectrumSSetFunctor.map g).app 0).app k (Quot.mk _ (some a))) =
      (g.app ((1 : ℕ) : SegalGamma)).app k a :=
  rfl

/-- The first level is the bar construction: the value at `⟨k⟩` in degree `k`. -/
theorem nonempty_levelOne_equiv (h : ∀ k, Unique ((A.obj (0 : ℕ)).obj k)) (k : ℕ) :
    Nonempty (((deloopingSpectrumSSet A).X 1) _⦋k⦌ ≃ (A.obj (k : SegalGamma)) _⦋k⦌) := by
  have hk : (sphereIndex 1).obj (op ⦋k⦌) = (k : SegalGamma) := one_mul k
  exact ⟨(reducedEquiv ((sphereIndex 1).obj (op ⦋k⦌), op ⦋k⦌) (h _)).trans
    (Equiv.cast (congrArg (fun m : SegalGamma => (A.obj m) _⦋k⦌) hk))⟩

/-- When `A⟨0⟩` is a point, every level is the value of `A` at the sphere, degree by degree, and
the structure map is `A` of the inclusion of the slice. -/
theorem exists_level_equiv (h : ∀ k, Unique ((A.obj (0 : ℕ)).obj k)) :
    ∃ e : ∀ (n : ℕ) (k : SimplexCategoryᵒᵖ),
        (deloopingLevel A n).obj k ≃ (A.obj ((sphereIndex n).obj k)).obj k,
      ∀ (n : ℕ) (k : SimplexCategoryᵒᵖ) (x : (deloopingLevel A n).obj k)
        (d : (Δ[1] : SSet.{0}).obj k),
        e (n + 1) k (((deloopingSpectrumSSet A).σ n).app k (x, d)) =
          (A.map (sliceMap n d)).app k (e n k x) := by
  refine ⟨fun n k => reducedEquiv ((sphereIndex n).obj k, k) (h k), fun n k x d => ?_⟩
  obtain ⟨_ | a⟩ := x
  · change (A.map (fromZero _)).app k (h k).default =
      (A.map (sliceMap n d)).app k ((A.map (fromZero _)).app k (h k).default)
    rw [← eq_fromZero (fromZero _ ≫ sliceMap n d), A.map_comp]
    rfl
  · change (A.obj ((sphereIndex (n + 1)).obj k)).map (𝟙 k) ((A.map (sliceMap n d)).app k a) = _
    exact ConcreteCategory.congr_hom
      ((A.obj ((sphereIndex (n + 1)).obj k)).map_id k) ((A.map (sliceMap n d)).app k a)

/-- The Γ-space of the pointed sets `⟨m⟩` themselves, discrete. -/
def labels : SegalGamma ⥤ SSet.{0} where
  obj m := (Functor.const _).obj (Fin ((show ℕ from m) + 1))
  map f := (Functor.const _).map (↾f.hom.toFun)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- It is a point at `⟨0⟩`. -/
@[implicit_reducible]
def labelsZero (k : SimplexCategoryᵒᵖ) : Unique ((labels.obj (0 : ℕ)).obj k) :=
  inferInstanceAs (Unique (Fin 1))

/-- The levels of `labels` are the spheres: `k^n + 1` simplices in degree `k`. -/
theorem card_deloopingLevel_labels (n k : ℕ) :
    Nat.card (((deloopingSpectrumSSet labels).X n) _⦋k⦌) = k ^ n + 1 := by
  have hi : ∀ m : ℕ, (show ℕ from (sphereIndex m).obj (op ⦋k⦌)) = k ^ m := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      change (show ℕ from (sphereIndex m).obj (op ⦋k⦌)) * k = k ^ (m + 1)
      rw [ih, pow_succ]
  refine (Nat.card_congr (reducedEquiv ((sphereIndex n).obj (op ⦋k⦌), op ⦋k⦌) (labelsZero _))).trans
    ((Nat.card_fin _).trans ?_)
  exact congrArg (· + 1) (hi n)

/-- The inner face of the first level of `labels` is the fold map: both points of `⟨2⟩` go to the
point of `⟨1⟩`, while each outer face keeps one of them. -/
theorem faces_levelOne_labels :
    let d : Fin 3 → Fin 3 → ((deloopingSpectrumSSet labels).X 1) _⦋1⦌ := fun i a =>
      ((deloopingSpectrumSSet labels).X 1).δ i (Quot.mk _ (some a))
    d 1 1 = Quot.mk _ (some (1 : Fin 2)) ∧ d 1 2 = Quot.mk _ (some (1 : Fin 2)) ∧
      d 0 1 = Quot.mk _ (some (0 : Fin 2)) ∧ d 0 2 = Quot.mk _ (some (1 : Fin 2)) :=
  ⟨congrArg (fun a : Fin 2 => Quot.mk _ (some a)) (Fin.ext (by decide +kernel)),
    congrArg (fun a : Fin 2 => Quot.mk _ (some a)) (Fin.ext (by decide +kernel)),
    congrArg (fun a : Fin 2 => Quot.mk _ (some a)) (Fin.ext (by decide +kernel)),
    congrArg (fun a : Fin 2 => Quot.mk _ (some a)) (Fin.ext (by decide +kernel))⟩

/-- The edge of the first level of `labels` that the point `b` of `⟨1⟩` gives. -/
def edge (b : Fin 2) : ((deloopingSpectrumSSet labels).X 1) _⦋1⦌ :=
  Quot.mk _ (some b)

/-- The `i`-th face of the triangle of the first level of `labels` that the point `a` of `⟨2⟩`
gives. -/
def face (i a : Fin 3) : ((deloopingSpectrumSSet labels).X 1) _⦋1⦌ :=
  ((deloopingSpectrumSSet labels).X 1).δ i (Quot.mk _ (some a))

/-- In short: the inner face folds the two points, and each outer face keeps one of them. -/
theorem face_eq_edge :
    face 1 1 = edge 1 ∧ face 1 2 = edge 1 ∧ face 0 1 = edge 0 ∧ face 0 2 = edge 1 :=
  faces_levelOne_labels

/-- The triangles of the interval with one, respectively two, vertices at `1`. -/
def triangle (twice : Bool) : (Δ[1] : SSet.{0}) _⦋2⦌ :=
  SSet.stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
    ⟨if twice then ![0, 1, 1] else ![0, 0, 1], by cases twice <;> decide⟩)

/-- The structure map keeps two slices of the suspension apart, and neither is the base point. -/
theorem structMap_separates_slices :
    let x : (deloopingLevel labels 0) _⦋2⦌ := Quot.mk _ (some (1 : Fin 2))
    let s : (Δ[1] : SSet.{0}) _⦋2⦌ → (deloopingLevel labels 1) _⦋2⦌ := fun e =>
      ((deloopingSpectrumSSet labels).σ 0).app (op ⦋2⦌) ⟨x, e⟩
    s (triangle false) ≠ s (triangle true) ∧
      s (triangle true) ≠ Quot.mk _ none ∧ s (triangle false) ≠ Quot.mk _ none := by
  intro x s
  let v : (deloopingLevel labels 1) _⦋2⦌ → Fin 3 :=
    reducedEquiv (A := labels) ((sphereIndex 1).obj (op ⦋2⦌), op ⦋2⦌) (labelsZero _)
  let g : (Δ[1] : SSet.{0}) _⦋2⦌ → Fin 2 → Fin 3 := fun e =>
    ((SegalGamma.smashRight.map (SegalGamma.ofSimplex.map (SSet.stdSimplex.objEquiv e).op)).app
      ((1 : ℕ) : SegalGamma)).hom.toFun
  let iv : Fin 2 → Fin 2 := (SegalGamma.smashRightOneIso.inv.app ((1 : ℕ) : SegalGamma)).hom.toFun
  have hiv : iv 1 = 1 := by
    have hid : ∀ j : Fin 2, (SegalGamma.smashRightOneIso.hom.app ((1 : ℕ) : SegalGamma)).hom.toFun
        (iv j) = j := fun j =>
      congrFun (congrArg (fun f => f.hom.toFun)
        (SegalGamma.smashRightOneIso.inv_hom_id_app ((1 : ℕ) : SegalGamma))) j
    rcases Fin.exists_fin_two.1 ⟨iv 1, rfl⟩ with h | h
    · have h' := hid 1
      rw [h] at h'
      exact absurd (h'.symm.trans
        (SegalGamma.smashRightOneIso.hom.app ((1 : ℕ) : SegalGamma)).hom.map_point)
        (show ¬((1 : Fin 2) = 0) by decide)
    · exact h
  have hs : ∀ e, v (s e) = g e (iv 1) := fun e => rfl
  have h₁ : v (s (triangle false)) = 2 :=
    (hs _).trans ((congrArg (g _) hiv).trans (Fin.ext (by decide +kernel)))
  have h₂ : v (s (triangle true)) = 1 :=
    (hs _).trans ((congrArg (g _) hiv).trans (Fin.ext (by decide +kernel)))
  have h₀ : v (Quot.mk _ none) = 0 := rfl
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact absurd ((h₁.symm.trans (congrArg v h)).trans h₂) (by decide)
  · exact absurd ((h₂.symm.trans (congrArg v h)).trans h₀) (by decide)
  · exact absurd ((h₁.symm.trans (congrArg v h)).trans h₀) (by decide)

/-- The spectrum of spaces has as zeroth space the realisation of the value at `⟨1⟩`. -/
theorem nonempty_space_zero_homeomorph (h : ∀ k, Unique ((A.obj (0 : ℕ)).obj k)) :
    Nonempty ((deloopingSpectrum.obj A).space 0 ≃ₜ SSet.toTop.obj (A.obj ((1 : ℕ) : SegalGamma))) :=
  ⟨TopCat.homeoOfIso (SSet.toTop.mapIso (levelZeroIso h))⟩

/-- The spaces of the spectrum are the realisations of the levels, so points for a constant
Γ-space and, for `labels`, spheres with `k ^ n + 1` simplices in degree `k`. -/
theorem nonempty_space_homeomorph (A : SegalGamma ⥤ SSet.{0}) (n : ℕ) :
    Nonempty
      ((deloopingSpectrum.obj A).space n ≃ₜ SSet.toTop.obj ((deloopingSpectrumSSet A).X n)) :=
  ⟨Homeomorph.refl _⟩

/-- Some simplex of the interval is cut at any given non-base point of `⟨k⟩`. -/
theorem exists_cut_eq (k : SimplexCategoryᵒᵖ) (b : Fin k.unop.len) :
    ∃ e : (Δ[1] : SSet.{0}).obj k,
      (SegalGamma.ofSimplex.map (SSet.stdSimplex.objEquiv e).op).hom.toFun (1 : Fin 2) =
        b.succ := by
  let f : Fin (k.unop.len + 1) →o Fin 2 :=
    ⟨fun i => if i ≤ b.castSucc then 0 else 1, fun i j hij => by
      dsimp only
      split_ifs
      all_goals
        first | (exact le_rfl) | (exact Fin.zero_le _) | (simp only [Fin.le_def] at *; omega)⟩
  refine ⟨SSet.stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk f), ?_⟩
  change cutIndex f 1 = b.succ
  have : (Finset.univ.filter fun i => f i < 1) = Finset.Iic b.castSucc := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iic]
    change (if i ≤ b.castSucc then (0 : Fin 2) else 1) < 1 ↔ i ≤ b.castSucc
    split_ifs with h <;> simp [h]
  simp only [cutIndex, this, Fin.card_Iic]
  apply Fin.ext
  simp [Nat.mod_eq_of_lt (Nat.succ_lt_succ b.isLt)]

/-- The structure maps of `labels` are onto at every stage: every simplex of `S^(n+1)` lies in a
slice of the suspension of `S^n`. -/
theorem structMap_surjective_labels (n : ℕ) (k : SimplexCategoryᵒᵖ) :
    Function.Surjective (((deloopingSpectrumSSet labels).σ n).app k) := by
  let E : ∀ m : ℕ,
      (deloopingLevel labels m).obj k ≃ Fin ((show ℕ from (sphereIndex m).obj k) + 1) :=
    fun m => reducedEquiv ((sphereIndex m).obj k, k) (labelsZero k)
  have key : ∀ (x : Fin ((show ℕ from (sphereIndex n).obj k) + 1)) (e : (Δ[1] : SSet.{0}).obj k),
      E (n + 1) (((deloopingSpectrumSSet labels).σ n).app k ((E n).symm x, e)) =
        (sliceMap n e).hom.toFun x := fun x e => rfl
  intro y
  obtain ⟨j, rfl⟩ := (E (n + 1)).symm.surjective y
  suffices ∃ x e, (sliceMap n e).hom.toFun x = j by
    obtain ⟨x, e, h⟩ := this
    exact ⟨((E n).symm x, e), (E (n + 1)).injective ((key x e).trans
      (h.trans ((E (n + 1)).apply_symm_apply j).symm))⟩
  refine Fin.cases ?_ (fun i => ?_) j
  · exact ⟨0, SSet.stdSimplex.const 1 0 k, (sliceMap n _).hom.map_point⟩
  let p : Fin (show ℕ from (sphereIndex n).obj k) × Fin k.unop.len :=
    finProdFinEquiv.symm (i : Fin ((show ℕ from (sphereIndex n).obj k) * k.unop.len))
  obtain ⟨a, b, hp⟩ : ∃ a b, p = (a, b) := ⟨_, _, rfl⟩
  obtain ⟨e, he⟩ := exists_cut_eq k b
  let z : Fin ((show ℕ from (sphereIndex n).obj k) * 1 + 1) :=
    (finProdFinEquiv (a, (0 : Fin 1))).succ
  refine ⟨(SegalGamma.smashRightOneIso.hom.app ((sphereIndex n).obj k)).hom.toFun z, e, ?_⟩
  change ((SegalGamma.smashRight.map
    (SegalGamma.ofSimplex.map (SSet.stdSimplex.objEquiv e).op)).app _).hom.toFun
      ((SegalGamma.smashRightOneIso.inv.app _).hom.toFun
        ((SegalGamma.smashRightOneIso.hom.app _).hom.toFun z)) = _
  refine (congrArg _ (congrFun (congrArg (fun f => f.hom.toFun)
    (SegalGamma.smashRightOneIso.hom_inv_id_app ((sphereIndex n).obj k))) z)).trans ?_
  have hg : InfinityCat.FinPtd.ofGamma.{0}.map
      (SegalGamma.ofSimplex.map (SSet.stdSimplex.objEquiv e).op)
      (0 : Fin 1) = some b := by
    refine (dif_neg ?_).trans (congrArg some ((Fin.pred_eq_iff_eq_succ _).2 he))
    exact fun h => Fin.succ_ne_zero b (he.symm.trans h)
  change ((InfinityCat.FinPtd.ofGamma.{0}.map (𝟙 ((sphereIndex n).obj k))
      (finProdFinEquiv.symm (finProdFinEquiv (a, (0 : Fin 1)))).1).bind fun x =>
      (InfinityCat.FinPtd.ofGamma.{0}.map (SegalGamma.ofSimplex.map (SSet.stdSimplex.objEquiv e).op)
        (finProdFinEquiv.symm (finProdFinEquiv (a, (0 : Fin 1)))).2).map
          fun y => finProdFinEquiv (x, y)).elim 0 Fin.succ = _
  rw [Equiv.symm_apply_apply, InfinityCat.FinPtd.ofGamma.{0}.map_id, hg]
  exact congrArg Fin.succ ((congrArg finProdFinEquiv hp.symm).trans
    (finProdFinEquiv.apply_symm_apply _))

/-- So are the structure maps of the spectrum of spaces: every point of the sphere of the next
stage is the image of a point of the sphere before and a time in the interval. -/
theorem structMap_surjective_deloopingSpectrum_labels (n : ℕ) :
    Function.Surjective ((deloopingSpectrum.obj labels).structMap n) := by
  intro q
  obtain ⟨k, y, z, rfl⟩ := SSet.exists_toTopSimplexMap_eq q
  obtain ⟨⟨x, e⟩, rfl⟩ := structMap_surjective_labels n (op k) y
  exact ⟨(intervalWeight e z, SSet.toTopSimplexMap x z),
    SpectrumRealisationSanity.structMap_realisation_simplex
      (deloopingSpectrumSSet labels) n x e z⟩

section

open Limits

variable {n : ℕ} {k : SimplexCategoryᵒᵖ}

/-- The number of a simplex of a level of `labels`. -/
noncomputable def label (n : ℕ) (k : SimplexCategoryᵒᵖ) :
    (deloopingLevel labels n).obj k ≃ Fin ((show ℕ from (sphereIndex n).obj k) + 1) :=
  reducedEquiv ((sphereIndex n).obj k, k) (labelsZero k)

/-- The part of `S^n × Δ[1]` that the suspension collapses: `∗ × Δ[1] ∪ S^n × ∂Δ[1]`. -/
noncomputable def collapsed (n : ℕ) : (deloopingLevel labels n ⊗ Δ[1]).Subcomplex :=
  (SSet.Subcomplex.range ((deloopingSpectrumSSet labels).base n)).unionProd ∂Δ[1]

/-- The pair of the label of a simplex of the suspension. -/
theorem indexPair_label_σ (x : (deloopingLevel labels n).obj k) (e : (Δ[1] : SSet.{0}).obj k) :
    Assembly.indexPair (m := (show ℕ from (sphereIndex n).obj k)) (j := k.unop.len)
        (label (n + 1) k (((deloopingSpectrumSSet labels).σ n).app k (x, e))) =
      if label n k x = 0 ∨ cutIndex (SSet.stdSimplex.objEquiv e).toOrderHom 1 = 0
      then (0, 0) else (label n k x, cutIndex (SSet.stdSimplex.objEquiv e).toOrderHom 1) := by
  obtain ⟨a, rfl⟩ := (label n k).symm.surjective x
  rw [Equiv.apply_symm_apply]
  exact Assembly.indexPair_sliceMap n e a

/-- The collapsed part, by labels. -/
theorem mem_collapsed_iff (p : (deloopingLevel labels n ⊗ Δ[1]).obj k) :
    p ∈ (collapsed n).obj k ↔
      label n k p.1 = 0 ∨ cutIndex (SSet.stdSimplex.objEquiv p.2).toOrderHom 1 = 0 := by
  refine (SSet.Subcomplex.mem_unionProd_iff _ _ p).trans ?_
  rw [or_comm]
  refine or_congr ⟨?_, fun h => ⟨PUnit.unit, (label n k).injective ?_⟩⟩
    (cutIndex_eq_zero_iff_mem_boundary p.2).symm
  · rintro ⟨u, hu⟩
    exact (congrArg (label n k) hu).symm.trans rfl
  · exact (show label n k (Quot.mk _ none) = 0 from rfl).trans h.symm

/-- The structure map identifies two simplices exactly if they are equal or both collapsed. -/
theorem σ_labels_eq_iff (p q : (deloopingLevel labels n ⊗ Δ[1]).obj k) :
    ((deloopingSpectrumSSet labels).σ n).app k p = ((deloopingSpectrumSSet labels).σ n).app k q ↔
      p = q ∨ p ∈ (collapsed n).obj k ∧ q ∈ (collapsed n).obj k := by
  obtain ⟨x, e⟩ := p
  obtain ⟨y, e'⟩ := q
  refine Iff.trans ?_
    (or_congr Iff.rfl (and_congr (mem_collapsed_iff _) (mem_collapsed_iff _))).symm
  refine ((label (n + 1) k).apply_eq_iff_eq.symm.trans
    Assembly.indexPair_injective.eq_iff.symm).trans ?_
  refine (Iff.of_eq (congrArg₂ Eq (indexPair_label_σ x e) (indexPair_label_σ y e'))).trans ?_
  constructor
  · intro h
    split_ifs at h with h₁ h₂ h₂
    · exact Or.inr ⟨h₁, h₂⟩
    · exact absurd (congrArg Prod.fst h).symm (not_or.1 h₂).1
    · exact absurd (congrArg Prod.fst h) (not_or.1 h₁).1
    · obtain ⟨hx, he⟩ := Prod.ext_iff.1 h
      exact Or.inl (Prod.ext ((label n k).injective hx) ((indexSimplex_cutIndex_eq e fun h' =>
        (not_or.1 h₁).2 ((cutIndex_eq_zero_iff_mem_boundary e).2 h')).symm.trans
          ((congrArg Assembly.indexSimplex he).trans (indexSimplex_cutIndex_eq e' fun h' =>
            (not_or.1 h₂).2 ((cutIndex_eq_zero_iff_mem_boundary e').2 h')))))
  · rintro (h | ⟨h₁, h₂⟩)
    · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
      rfl
    · rw [if_pos h₁, if_pos h₂]

/-- The levels of `labels` are the simplicial spheres: the next level is the suspension of the
one before, `S^n × Δ[1]` with `∗ × Δ[1] ∪ S^n × ∂Δ[1]` collapsed. -/
theorem isPushout_σ_labels (n : ℕ) :
    IsPushout (toUnit _) (collapsed n).ι ((deloopingSpectrumSSet labels).base (n + 1))
      ((deloopingSpectrumSSet labels).σ n) := by
  refine IsPushout.of_forall_isPushout_app fun k => ?_
  have hσ : ∀ p ∈ (collapsed n).obj k, ((deloopingSpectrumSSet labels).σ n).app k p =
      ((deloopingSpectrumSSet labels).base (n + 1)).app k PUnit.unit := fun p hp => by
    refine ((σ_labels_eq_iff p
      ((Quot.mk _ none : (deloopingLevel labels n).obj k), p.2)).2
        (Or.inr ⟨hp, (mem_collapsed_iff _).2 (Or.inl rfl)⟩)).trans ?_
    exact reducedGamma.map_base labels _
  have : Mono (((deloopingSpectrumSSet labels).base (n + 1)).app k) :=
    (mono_iff_injective _).2 fun a b _ => Subsingleton.elim (α := PUnit) a b
  refine Types.isPushout_of_isPullback_of_mono' ((Types.isPullback_iff _ _ _ _).2
    ⟨?_, fun x y h => Subtype.ext h.2, fun u p hp => ?_⟩) ?_ fun p q hp hq h => ?_
  · ext x
    exact (hσ x.1 x.2).symm
  · refine ⟨⟨p, ?_⟩, Subsingleton.elim (α := PUnit) _ _, rfl⟩
    have h' : ((deloopingSpectrumSSet labels).σ n).app k p =
        ((deloopingSpectrumSSet labels).σ n).app k
          ((Quot.mk _ none : (deloopingLevel labels n).obj k), p.2) :=
      hp.symm.trans (reducedGamma.map_base labels _).symm
    rcases (σ_labels_eq_iff p _).1 h' with e | e
    · rw [e]
      exact (mem_collapsed_iff _).2 (Or.inl rfl)
    · exact e.1
  · refine Set.eq_univ_of_forall fun y => ?_
    obtain ⟨p, rfl⟩ := structMap_surjective_labels n k y
    exact Or.inr ⟨p, rfl⟩
  · rcases (σ_labels_eq_iff p q).1 h with e | e
    · exact e
    · exact absurd ⟨⟨p, e.1⟩, rfl⟩ hp

/-- The realisation of the point has one point. -/
theorem subsingleton_toTop_unit : Subsingleton (SSet.toTop.obj (𝟙_ SSet.{0}) : TopCat) := by
  refine ⟨fun a b => ?_⟩
  obtain ⟨i, x, z, rfl⟩ := SSet.exists_toTopSimplexMap_eq a
  obtain ⟨j, y, w, rfl⟩ := SSet.exists_toTopSimplexMap_eq b
  have key : ∀ (i : SimplexCategory) (x : (𝟙_ SSet.{0}).obj (op i))
      (z : _root_.stdSimplex ℝ (Fin (i.len + 1))),
      SSet.toTopSimplexMap x z = SSet.toTopSimplexMap
        (show (𝟙_ SSet.{0}).obj (op ⦋0⦌) from PUnit.unit) (_root_.stdSimplex.vertex 0) :=
    fun i x z => (SSet.toTopSimplexMap_map (X := 𝟙_ SSet.{0}) (SimplexCategory.const i ⦋0⦌ 0)
      PUnit.unit z).trans (congrArg _ (Subsingleton.elim (α := _root_.stdSimplex ℝ (Fin 1)) _ _))
  exact (key i x z).trans (key j y w).symm

/-- The collapsed part realises to the two ends and the slice over the base point. -/
theorem mem_range_toTop_collapsed_iff (n : ℕ) (y : |deloopingLevel labels n|) (t : unitInterval) :
    (Realization.prodInterval (deloopingLevel labels n)).symm (y, t) ∈
        Set.range (SSet.toTop.map (collapsed n).ι) ↔
      (t = 0 ∨ t = 1) ∨ y = realisedBase (deloopingSpectrumSSet labels) n := by
  let E := deloopingSpectrumSSet labels
  have hbase : ∀ {j : SimplexCategory} (u : (𝟙_ SSet.{0}).obj (op j))
      (z : _root_.stdSimplex ℝ (Fin (j.len + 1))),
      SSet.toTopSimplexMap ((E.base n).app (op j) u) z = realisedBase E n := fun {j} u z => by
    refine (congrArg (fun x => SSet.toTopSimplexMap (X := E.X n) x z)
      (NatTrans.naturality_apply (E.base n) (SimplexCategory.const j ⦋0⦌ 0).op PUnit.unit)).trans ?_
    refine (SSet.toTopSimplexMap_map _ _ _).trans ?_
    exact congrArg _ (Subsingleton.elim (α := _root_.stdSimplex ℝ (Fin 1)) _ _)
  constructor
  · rintro ⟨r, hr⟩
    obtain ⟨j, ⟨⟨x, e⟩, hp⟩, z, rfl⟩ := SSet.exists_toTopSimplexMap_eq r
    have h := congrArg (Realization.prodInterval (E.X n))
      ((SSet.toTop_map_toTopSimplexMap (collapsed n).ι _ z).symm.trans hr)
    replace h := h.trans ((Realization.prodInterval (E.X n)).apply_symm_apply (y, t))
    obtain rfl : intervalWeight e z = t :=
      (Realization.height_toTopSimplexMap (Y := E.X n) (x, e) z).symm.trans (congrArg Prod.snd h)
    obtain rfl : SSet.toTopSimplexMap x z = y :=
      (Realization.base_toTopSimplexMap (Y := E.X n) (x, e) z).symm.trans (congrArg Prod.fst h)
    rcases (SSet.Subcomplex.mem_unionProd_iff _ _ _).1 hp with he | ⟨u, hu⟩
    · exact Or.inl (intervalWeight_boundary e he z)
    · exact Or.inr ((congrArg (fun x => SSet.toTopSimplexMap (X := E.X n) x z) hu.symm).trans
        (hbase u z))
  · have mk : ∀ {j : SimplexCategory} (p : (E.X n ⊗ Δ[1]).obj (op j)),
        p ∈ (collapsed n).obj (op j) → ∀ z, SSet.toTopSimplexMap p z ∈
          Set.range (SSet.toTop.map (collapsed n).ι) := fun p hp z =>
      ⟨SSet.toTopSimplexMap (X := (collapsed n : SSet.{0})) ⟨p, hp⟩ z,
        SSet.toTop_map_toTopSimplexMap _ _ _⟩
    intro h
    obtain ⟨i, a, w, rfl⟩ := SSet.exists_toTopSimplexMap_eq y
    rcases h with (rfl | rfl) | h
    · refine Eq.subst (motive := fun q => q ∈ _)
        ((Realization.prodInterval_symm_zero _).trans (SSet.toTop_map_toTopSimplexMap _ a w)).symm
        (mk _ ((SSet.Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl
          ((Iff.rfl : _ ↔ ¬ Function.Surjective _).2 fun hs => by
            obtain ⟨b, hb⟩ := hs 1
            exact absurd hb (show ¬(0 : Fin 2) = 1 by decide)))) w)
    · refine Eq.subst (motive := fun q => q ∈ _)
        ((Realization.prodInterval_symm_one _).trans (SSet.toTop_map_toTopSimplexMap _ a w)).symm
        (mk _ ((SSet.Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl
          ((Iff.rfl : _ ↔ ¬ Function.Surjective _).2 fun hs => by
            obtain ⟨b, hb⟩ := hs 0
            exact absurd hb (show ¬(1 : Fin 2) = 0 by decide)))) w)
    · let e₁ : (Δ[1] : SSet.{0}) _⦋1⦌ := SpectrumRealisationSanity.interval
      let z₁ := stdSimplexHomeomorphUnitInterval.symm t
      have ht : intervalWeight e₁ z₁ = t :=
        (SpectrumRealisationSanity.intervalWeight_interval z₁).trans
          (stdSimplexHomeomorphUnitInterval.apply_symm_apply t)
      have e := SpectrumRealisationSanity.prodInterval_symm_toTopSimplexMap (E.X n) (k := ⦋1⦌)
        ((E.base n).app (op ⦋1⦌) PUnit.unit) e₁ z₁
      rw [hbase, ht] at e
      exact Eq.subst (motive := fun q => q ∈ _)
        ((congrArg (fun q => (Realization.prodInterval (E.X n)).symm (q, t)) h).trans e).symm
        (mk _ ((SSet.Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr ⟨PUnit.unit, rfl⟩)) z₁)

/-- After realisation the next space of `labels` is the suspension of the one before: the
structure map is a quotient map and collapses exactly the two ends and the slice over the base
point.  The zeroth space being two points, the spaces are the spheres. -/
theorem structMap_labels_isQuotientMap (n : ℕ) :
    let S := deloopingSpectrum.obj labels
    let collapse := fun p : unitInterval × S.space n => (p.1 = 0 ∨ p.1 = 1) ∨ p.2 = S.base n
    Topology.IsQuotientMap (S.structMap n) ∧
      ∀ p q, S.structMap n p = S.structMap n q ↔ p = q ∨ collapse p ∧ collapse q := by
  intro S collapse
  let E := deloopingSpectrumSSet labels
  let c : unitInterval × |E.X n| ≃ₜ |E.X n ⊗ Δ[1]| :=
    (Homeomorph.prodComm _ _).trans (Realization.prodInterval (E.X n)).symm
  have hS : ∀ p, S.structMap n p = SSet.toTop.map (E.σ n) (c p) := fun p => rfl
  have sqT := (isPushout_σ_labels n).map SSet.toTop
  have hsub := subsingleton_toTop_unit
  have hl : ∀ V : Set (SSet.toTop.obj (𝟙_ SSet.{0}) : TopCat), IsOpen V := fun V => by
    rcases V.eq_empty_or_nonempty.imp id (Subsingleton.eq_univ_of_nonempty (s := V)) with h | h <;>
      rw [h]
    exacts [isOpen_empty, isOpen_univ]
  have hcol : ∀ p, collapse p ↔ c p ∈ Set.range (SSet.toTop.map (collapsed n).ι) := fun p => by
    exact (mem_range_toTop_collapsed_iff n p.2 p.1).symm
  refine ⟨(Topology.isQuotientMap_iff _).2
    ⟨Topology.isCoinducing_iff.2 fun U =>
      ⟨fun hU => ?_, fun hU => hU.preimage (S.structMap n).continuous⟩,
      structMap_surjective_deloopingSpectrum_labels n⟩,
    fun p q => ⟨fun h => ?_, ?_⟩⟩
  · have hr : IsOpen (SSet.toTop.map (E.σ n) ⁻¹' U) := (c.isOpen_preimage).1 hU
    refine (TopCat.isOpen_iff_of_isColimit _ sqT.isColimit U).2 fun j => ?_
    rcases j with _ | _ | _
    · exact (hl (SSet.toTop.map (E.base (n + 1)) ⁻¹' U)).preimage
        (SSet.toTop.map (toUnit _)).hom.continuous
    · exact hl _
    · exact hr
  · classical
    let R := Set.range (SSet.toTop.map (collapsed n).ι)
    let g : |E.X n ⊗ Δ[1]| → Option |E.X n ⊗ Δ[1]| := fun x => if x ∈ R then none else some x
    have sqS := sqT.map (forget TopCat)
    have hg : ∀ a b, SSet.toTop.map (E.σ n) a = SSet.toTop.map (E.σ n) b → g a = g b := by
      intro a b hab
      let φ := sqS.desc (↾fun _ => (none : Option |E.X n ⊗ Δ[1]|)) (↾g)
        (ConcreteCategory.hom_ext _ _ fun x => by
          exact (if_pos (show SSet.toTop.map (collapsed n).ι x ∈ R from ⟨x, rfl⟩)).symm)
      have hφ : ∀ x, φ (SSet.toTop.map (E.σ n) x) = g x := fun x =>
        ConcreteCategory.congr_hom (sqS.inr_desc _ _ _) x
      rw [← hφ, ← hφ, hab]
    have h' := hg (c p) (c q) ((hS p).symm.trans (h.trans (hS q)))
    simp only [g] at h'
    split_ifs at h' with h₁ h₂ h₂
    · exact Or.inr ⟨(hcol p).2 h₁, (hcol q).2 h₂⟩
    · exact Or.inl (c.injective (Option.some.inj h'))
  · rintro (rfl | ⟨hp, hq⟩)
    · rfl
    · have hbase : ∀ p, collapse p → S.structMap n p = S.base (n + 1) := by
        rintro ⟨t, y⟩ ((rfl | rfl) | rfl)
        exacts [S.structMap_zero n y, S.structMap_one n y, S.structMap_base n t]
      exact (hbase p hp).trans (hbase q hq).symm

/-- The discrete Γ-space of the pointed maps out of `⟨m⟩`. -/
def mapsOut (m : ℕ) : SegalGamma ⥤ SSet.{0} :=
  coyoneda.obj (op (m : SegalGamma)) ⋙ Functor.const SimplexCategoryᵒᵖ

/-- Evaluation at a point of `⟨m⟩`. -/
def evalAt (m : ℕ) (j : Fin m) : mapsOut m ⟶ labels where
  app p :=
    { app := fun _ => ↾fun f => ((f : @Quiver.Hom SegalGamma _ m p).hom.toFun j.succ :
        Fin ((show ℕ from p) + 1)) }
  naturality _ _ _ := rfl

/-- It has one simplex at `⟨0⟩`. -/
@[implicit_reducible]
def mapsOutZero (m : ℕ) (k : SimplexCategoryᵒᵖ) : Unique (((mapsOut m).obj (0 : ℕ)).obj k) where
  default := InducedCategory.homMk { toFun := fun _ => 0, map_point := rfl }
  uniq _ := InducedCategory.hom_ext
    (Pointed.Hom.ext (funext fun _ => Subsingleton.elim (α := Fin 1) _ _))

/-- The spectrum of the maps out of `⟨m⟩` is levelwise the product of `m` copies of that of
`labels`, the sphere spectrum, by the evaluations. -/
theorem bijective_levels_mapsOut (m n : ℕ) (k : SimplexCategoryᵒᵖ) :
    Function.Bijective fun (x : (deloopingLevel (mapsOut m) n).obj k) (j : Fin m) =>
      ((deloopingSpectrumSSetFunctor.map (evalAt m j)).app n).app k x := by
  let E := reducedEquiv (A := mapsOut m) ((sphereIndex n).obj k, k) (mapsOutZero m k)
  have key : ∀ (f : @Quiver.Hom SegalGamma _ m ((sphereIndex n).obj k)) (j : Fin m),
      label n k (((deloopingSpectrumSSetFunctor.map (evalAt m j)).app n).app k (E.symm f)) =
        f.hom.toFun j.succ := fun _ _ => rfl
  refine (Function.Bijective.of_comp_iff _ E.symm.bijective).1
    ⟨fun f g h => InducedCategory.hom_ext (Pointed.Hom.ext (funext fun i => ?_)), fun y => ?_⟩
  · refine Fin.cases (f.hom.map_point.trans g.hom.map_point.symm) (fun j => ?_) i
    exact (key f j).symm.trans ((congrArg (label n k) (congrFun h j)).trans (key g j))
  · refine ⟨InducedCategory.homMk
      { toFun := Fin.cases (0 : Fin ((show ℕ from (sphereIndex n).obj k) + 1))
          fun j => label n k (y j)
        map_point := rfl }, funext fun j => (label n k).injective ((key _ j).trans ?_)⟩
    rfl

/-- Whatever the Γ-space, the levels after the zeroth have only the base point as vertex, so
they are connected. -/
theorem nonempty_unique_vertex (A : SegalGamma ⥤ SSet.{0}) (n : ℕ) :
    Nonempty (Unique (((deloopingSpectrumSSet A).X (n + 1)) _⦋0⦌)) :=
  ⟨{ default := Quot.mk _ none, uniq := fun x => reducedGamma.eq_base_zero A (op ⦋0⦌) x }⟩

/-- The zeroth space of the sphere spectrum is two points. -/
theorem card_space_zero_labels :
    Nat.card ((deloopingSpectrum.obj labels).space 0) = 2 := by
  let L : SSet.{0} := labels.obj ((1 : ℕ) : SegalGamma)
  obtain ⟨e⟩ := nonempty_space_zero_homeomorph (A := labels) labelsZero
  rw [Nat.card_congr e.toEquiv]
  let pt : Fin 2 → |L| := fun a =>
    SSet.toTopSimplexMap (show L.obj (op ⦋0⦌) from a) (_root_.stdSimplex.vertex (0 : Fin 1))
  let g : L ⟶ TopCat.toSSet.obj (TopCat.of (Fin 2)) :=
    { app := fun l => ↾fun a => (TopCat.toSSetObjEquiv _ l).symm
        (ContinuousMap.const _ (show Fin 2 from a))
      naturality := fun l m θ => rfl }
  have hpt : Function.Bijective pt := by
    refine ⟨fun a b hab => ?_, fun q => ?_⟩
    · have h := congrArg ((sSetTopAdj.homEquiv L (TopCat.of (Fin 2))).symm g) hab
      rw [IndiscreteSpectrum.homEquiv_symm_apply,
        IndiscreteSpectrum.homEquiv_symm_apply] at h
      exact h
    · obtain ⟨k, a, z, rfl⟩ := SSet.exists_toTopSimplexMap_eq q
      refine ⟨a, ?_⟩
      refine Eq.trans ?_ (SSet.toTopSimplexMap_map (SimplexCategory.const k ⦋0⦌ 0)
        (show L.obj (op ⦋0⦌) from a) z).symm
      exact congrArg (SSet.toTopSimplexMap (show L.obj (op ⦋0⦌) from a))
        (Subsingleton.elim (α := _root_.stdSimplex ℝ (Fin 1)) _ _)
  exact (Nat.card_congr (Equiv.ofBijective pt hpt)).symm.trans (Nat.card_fin 2)

/-- The sphere spectrum has a point other than the base point in its zeroth space, and its loop
leaves the base point at every interior time, as does the edge that the singular complex assigns
to that point. -/
theorem exists_singular_σ_labels_ne_base :
    ∃ x : (deloopingSpectrum.obj labels).space 0, x ≠ (deloopingSpectrum.obj labels).base 0 ∧
      ∀ t : unitInterval, t ≠ 0 → t ≠ 1 →
        TopCat.toSSetObjEquiv _ (op ⦋1⦌)
          (((singularSpectrum.obj (deloopingSpectrum.obj labels)).σ 0).app
          (op ⦋1⦌) ((TopCat.toSSetObjEquiv (TopCat.of ((deloopingSpectrum.obj labels).space 0))
            (op ⦋1⦌)).symm (ContinuousMap.const _ x), SpectrumRealisationSanity.interval))
          (stdSimplexHomeomorphUnitInterval.symm t) ≠ (deloopingSpectrum.obj labels).base 1 := by
  obtain ⟨x, hx, -⟩ := (Nat.card_eq_two_iff' ((deloopingSpectrum.obj labels).base 0)).1
    card_space_zero_labels
  refine ⟨x, hx, fun t h₀ h₁ => ?_⟩
  rw [SpectrumRealisationSanity.singular_σ_point, Homeomorph.apply_symm_apply,
    ← (deloopingSpectrum.obj labels).structMap_zero 0 x]
  intro h
  rcases ((structMap_labels_isQuotientMap 0).2 (t, x) (0, x)).1 h with e | ⟨e, -⟩
  · exact h₀ (congrArg Prod.fst e)
  · exact e.elim (fun e => e.elim h₀ h₁) hx

end

end DeloopingSpectrumSanity

end CobordismProgram
