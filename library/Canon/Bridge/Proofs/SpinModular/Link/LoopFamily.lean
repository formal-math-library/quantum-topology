import Canon.Bridge.Proofs.SpinModular.Link.InvertibleLoop
import Canon.Other.Proofs.Lemmas.Knot.LinkPoints.SelectComponents

/-!
# Several invertible loops beside a coloured link

Components of degree zero coloured by braiding classes are removed one after the other: each
multiplies the value by a scalar that depends on the degrees of the kept components and their
linking numbers with it.

## Main results

* `Canon.SpatialFramedLink.linkingMatrix_selectComponents`
* `Canon.SpinModular.value_loops_braidingClasses`
-/

noncomputable section

open CategoryTheory MonoidalCategory Function Set

universe v u

/-- The linking matrix of chosen components consists of the chosen entries. -/
theorem Canon.SpatialFramedLink.linkingMatrix_selectComponents (L : SpatialFramedLink) {m : ℕ}
    (f : Fin m ↪ Fin L.numComponents) (a b : Fin m) :
    (L.selectComponents f).linkingMatrix a b = L.linkingMatrix (f a) (f b) := by
  by_cases h : a = b
  · subst h
    dsimp only [linkingMatrix]
    erw [dif_pos rfl, dif_pos rfl]
    rfl
  · dsimp only [linkingMatrix]
    erw [dif_neg h, dif_neg (f.injective.ne h)]
    rfl

namespace Canon.SpinModular

open RibbonValue

variable {C : Type u} [Category.{v} C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C] [BraidedCategory C]
  [RibbonCategory C] [IsFusionCategory ℂ C] [Finite (SimpleClass C)]
  [HasScalarEnd_o ℂ (𝟙_ C)]
  {G : Type*} [AddCommGroup G] {deg : SimpleClass C → G}

/-- **Loops in braiding classes.** The components numbered by `p` have degree zero and braiding
classes of twist `χ c` as colours, those numbered by `q` are the others. -/
theorem value_loops_braidingClasses (hS : IsUnit (sMatrix ℂ C)) (h : IsDegree ℂ deg) (c : G) :
    ∀ (a : ℕ) {b : ℕ} (U : SpatialFramedLink) (p : Fin a ↪ Fin U.numComponents)
      (q : Fin b ↪ Fin U.numComponents) (_ : ∀ l, l ∈ range q ↔ l ∉ range p)
      (col : Fin U.numComponents → SimpleClass C) (χ : Fin a → AddChar G ℂ)
      (_ : ∀ j, IsBraidingClass deg (χ j) (col (p j))) (_ : ∀ j, deg (col (p j)) = 0)
      (_ : ∀ j, twistScalar ℂ (col (p j)).rep = χ j c),
      value ℂ (withLoops (emptyGraph C) U.toFramedLink (fun l => (col l).rep)
          (disjoint_emptyGraph _)) =
        (∏ j, qdim ℂ (col (p j)).rep *
          χ j (U.framingNumber (p j) • c + ∑ l, U.linkingMatrix (p j) (q l) • deg (col (q l)))) *
          value ℂ (withLoops (emptyGraph C) (U.selectComponents q).toFramedLink
            (fun l => (col (q l)).rep) (disjoint_emptyGraph _)) := by
  intro a
  induction a with
  | zero =>
    intro b U p q hq col χ _ _ _
    have hqs : Surjective q := fun l => (hq l).2 fun ⟨j, _⟩ => j.elim0
    let e := Equiv.ofBijective q ⟨q.injective, hqs⟩
    rw [Finset.univ_eq_empty, Finset.prod_empty, one_mul]
    have h1 := withLoops_isIsotopic_reindex (G := emptyGraph C)
      (L := (U.selectComponents q).toFramedLink) (L' := U.toFramedLink) e (fun _ => rfl)
      (fun l => (col (q l)).rep) (disjoint_emptyGraph _) (disjoint_emptyGraph _)
    refine ((value_eq_of_isIsotopic h1).trans ?_).symm
    congr 2
    funext l
    exact congrArg (fun x => (col x).rep) (e.apply_symm_apply l)
  | succ a ih =>
    intro b U p q hq col χ hJ hdeg hθ
    classical
    set i := p 0 with hi
    obtain ⟨m, ⟨ν⟩⟩ := Finite.exists_equiv_fin {l : Fin U.numComponents // l ≠ i}
    let r : Fin m ↪ Fin U.numComponents :=
      ⟨fun x => (ν.symm x).1, Subtype.val_injective.comp ν.symm.injective⟩
    have hpne : ∀ j : Fin a, p j.succ ≠ i := fun j hj => Fin.succ_ne_zero j (p.injective hj)
    have hqne : ∀ l, q l ≠ i := fun l hl => (hq (q l)).1 ⟨l, rfl⟩ ⟨0, hl.symm⟩
    let p' : Fin a ↪ Fin m :=
      ⟨fun j => ν ⟨p j.succ, hpne j⟩, fun j j' hj => Fin.succ_injective _ (p.injective
        (congrArg Subtype.val (ν.injective hj)))⟩
    let q' : Fin b ↪ Fin m :=
      ⟨fun l => ν ⟨q l, hqne l⟩, fun l l' hl => q.injective
        (congrArg Subtype.val (ν.injective hl))⟩
    have hrp : ∀ j, r (p' j) = p j.succ := fun j =>
      congrArg Subtype.val (ν.symm_apply_apply _)
    have hrq : ∀ l, r (q' l) = q l := fun l => congrArg Subtype.val (ν.symm_apply_apply _)
    have hq' : ∀ x, x ∈ range q' ↔ x ∉ range p' := fun x => by
      constructor
      · rintro ⟨l, rfl⟩ ⟨j, hj⟩
        have := congrArg r hj
        rw [hrp, hrq] at this
        exact (hq (q l)).1 ⟨l, rfl⟩ ⟨j.succ, this⟩
      · intro hx
        obtain ⟨l, hl⟩ := (hq (r x)).2 fun ⟨j, hj⟩ => by
          induction j using Fin.cases with
          | zero => exact (ν.symm x).2 hj.symm
          | succ j => exact hx ⟨j, r.injective ((hrp j).trans hj)⟩
        exact ⟨l, r.injective ((hrq l).trans hl)⟩
    have hstep := value_loops_braidingClass hS h (hJ 0) (L := U) (L' := U.selectComponents r) i
      ν.symm (fun _ => rfl) (fun x => col (r x)) (fun l => (col l).rep) (Iso.refl _) (fun _ => rfl)
    have hrec := ih (U.selectComponents r) p' q' hq' (fun x => col (r x)) (fun j => χ j.succ)
      (fun j => by show IsBraidingClass deg _ (col (r (p' j))); rw [hrp]; exact hJ j.succ)
      (fun j => by show deg (col (r (p' j))) = 0; rw [hrp]; exact hdeg j.succ)
      (fun j => by show twistScalar ℂ (col (r (p' j))).rep = _; rw [hrp]; exact hθ j.succ)
    refine hstep.trans ((congrArg _ hrec).trans ?_)
    rw [Fin.prod_univ_succ, ← mul_assoc]
    refine congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ (Finset.prod_congr rfl fun j _ => ?_)) ?_
    · rw [hθ, mul_assoc, AddChar.map_add_eq_mul, AddChar.map_zsmul_eq_zpow]
      refine congrArg (fun z : ℂ => qdim ℂ _ * ((χ 0) c ^ U.framingNumber i * z))
        (congrArg (χ 0) ?_)
      symm
      refine (Finset.sum_bij_ne_zero (fun l _ _ => q' l) (fun _ _ _ => Finset.mem_univ _)
        (fun l _ _ l' _ _ hl => q'.injective hl) (fun x _ hx => ?_) fun l _ _ => ?_)
      · by_cases hm : x ∈ range q'
        · obtain ⟨l, rfl⟩ := hm
          exact ⟨l, Finset.mem_univ _, by rw [← hrq]; exact hx, rfl⟩
        · obtain ⟨j, rfl⟩ := not_not.1 (mt (hq' x).2 hm)
          exact absurd (by rw [hrp, hdeg, smul_zero]) hx
      · show U.linkingMatrix (p 0) (q l) • deg (col (q l)) =
          U.linkingMatrix i (r (q' l)) • deg (col (r (q' l)))
        rw [hrq]
    · have hfr : (U.selectComponents r).framingNumber (p' j) = U.framingNumber (r (p' j)) := rfl
      show qdim ℂ (col (r (p' j))).rep * χ j.succ ((U.selectComponents r).framingNumber (p' j) • c +
        ∑ l, (U.selectComponents r).linkingMatrix (p' j) (q' l) • deg (col (r (q' l)))) = _
      rw [hfr, hrp]
      refine congrArg (fun x => qdim ℂ (col (p j.succ)).rep *
        χ j.succ (U.framingNumber (p j.succ) • c + x)) (Finset.sum_congr rfl fun l _ => ?_)
      rw [← hrp j, ← hrq l]
      exact congrArg (· • deg (col (r (q' l))))
        (SpatialFramedLink.linkingMatrix_selectComponents U r (p' j) (q' l))
    · have hl : ((U.selectComponents r).selectComponents q').toFramedLink.band =
          (U.selectComponents q).toFramedLink.band := funext fun l => by
        show (fun t => (⟨U.curve (r (q' l)) t, U.framing (r (q' l)) t⟩ :
          TangentBundle _ _)) = fun t => ⟨U.curve (q l) t, U.framing (q l) t⟩
        exact congrArg (fun x => fun t => (⟨U.curve x t, U.framing x t⟩ : TangentBundle _ _)) (hrq l)
      refine value_eq_of_isIsotopic ?_
      convert withLoops_isIsotopic_reindex (G := emptyGraph C)
        (L := ((U.selectComponents r).selectComponents q').toFramedLink)
        (L' := (U.selectComponents q).toFramedLink) (Equiv.refl _) (fun l => (congrFun hl l).symm)
        (fun l => (col (r (q' l))).rep) (disjoint_emptyGraph _) (disjoint_emptyGraph _) using 2
      · rfl
      · funext l
        exact congrArg (fun x => (col x).rep) (hrq l).symm

end Canon.SpinModular

end
