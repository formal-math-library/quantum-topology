import Canon.CobordismSingularities.Proofs.Looping.Geometry.FoldPart

/-!
# The fold of a structured family over one gap

The part of a structured family over a gap of the first direction, folded, is a structured family
in one direction fewer, whose graph is the image of the part of the graph over the gap.

## Main results

* `CobordismSingularities.Looping.exists_strSimplex_foldPart`: the folded structured family.
-/

open HigherBord Bundle Real
open scoped ContDiff Topology

noncomputable section

namespace CobordismSingularities.Looping

variable {r n d l : ℕ} {K : Fin (d + 1) → ℕ}

/-- The point with the given folded point. -/
def unfoldPoint (q : Fin (r + 1)) (y : Total (r + 1) d l) : Total r (d + 1) l :=
  (removeCoord q y.1, Fin.cons (tan (y.1 q) + 1 / 2) y.2.1, y.2.2)

/-- It undoes the fold. -/
theorem unfoldPoint_foldPoint (q : Fin (r + 1)) (x : Total r (d + 1) l) :
    unfoldPoint q (foldPoint q x) = x := by
  have h : (foldPoint q x).1 q = squash (x.2.1 0) :=
    Fin.insertNth_apply_same (α := fun _ => ℝ) q (squash (x.2.1 0)) x.1
  refine Prod.ext (removeCoord_insertNth _ _ _) (Prod.ext ?_ rfl)
  show Fin.cons (tan ((foldPoint q x).1 q) + 1 / 2) (Fin.tail x.2.1) = x.2.1
  rw [h, squash, tan_arctan, sub_add_cancel, Fin.cons_self_tail]

/-- The map on vectors. -/
def foldVertical (q : Fin (r + 1)) (x : Total r (d + 1) l) (w : (Fin r → ℝ) × (Fin (d + 1) → ℝ)) :
    (Fin (r + 1) → ℝ) × (Fin d → ℝ) :=
  (Fin.insertNth (α := fun _ => ℝ) q (w.2 0 / (1 + (x.2.1 0 - 1 / 2) ^ 2)) w.1, Fin.tail w.2)

/-- Its inverse. -/
def unfoldVertical (q : Fin (r + 1)) (x : Total r (d + 1) l) (v : (Fin (r + 1) → ℝ) × (Fin d → ℝ)) :
    (Fin r → ℝ) × (Fin (d + 1) → ℝ) :=
  (removeCoord q v.1, Fin.cons ((1 + (x.2.1 0 - 1 / 2) ^ 2) * v.1 q) v.2)

/-- The inverse on the left. -/
theorem unfoldVertical_foldVertical (q : Fin (r + 1)) (x : Total r (d + 1) l)
    (w : (Fin r → ℝ) × (Fin (d + 1) → ℝ)) :
    unfoldVertical q x (foldVertical q x w) = w := by
  have h : (foldVertical q x w).1 q = w.2 0 / (1 + (x.2.1 0 - 1 / 2) ^ 2) :=
    Fin.insertNth_apply_same (α := fun _ => ℝ) q (w.2 0 / (1 + (x.2.1 0 - 1 / 2) ^ 2)) w.1
  refine Prod.ext (removeCoord_insertNth _ _ _) ?_
  show Fin.cons (_ * (foldVertical q x w).1 q) (Fin.tail w.2) = w.2
  rw [h, mul_div_cancel₀ _ (by positivity), Fin.cons_self_tail]

/-- The inverse on the right. -/
theorem foldVertical_unfoldVertical (q : Fin (r + 1)) (x : Total r (d + 1) l)
    (v : (Fin (r + 1) → ℝ) × (Fin d → ℝ)) : foldVertical q x (unfoldVertical q x v) = v := by
  refine Prod.ext ?_ (Fin.tail_cons (α := fun _ : Fin (d + 1) => ℝ)
    ((1 + (x.2.1 0 - 1 / 2) ^ 2) * v.1 q) v.2)
  show Fin.insertNth (α := fun _ => ℝ) q
    (Fin.cons (α := fun _ => ℝ) ((1 + (x.2.1 0 - 1 / 2) ^ 2) * v.1 q) v.2 (0 : Fin (d + 1)) /
      (1 + (x.2.1 0 - 1 / 2) ^ 2))
    (removeCoord q v.1) = v.1
  rw [Fin.cons_zero, mul_div_cancel_left₀ _ (by positivity), insertNth_removeCoord]

variable {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)] [FiberBundle F E]
  [VectorBundle ℝ F E]

/-- The fold of a structured family over a gap, for positions among which the new one is. -/
theorem exists_strSimplex_foldPart_at (q : Fin (r + 1)) (σ : StrSimplex F E r n (d + 1) K l)
    (hnd : n ≤ d) (a : Fin (K 0)) :
    ∃ τ : StrSimplex F E (r + 1) n d (fun i => K i.succ) l, τ.I = (fun i : Fin d => σ.I i.succ) ∧
      τ.graphInf = foldGraph q '' (σ.graphInf ∩ gapSet (σ.I 0) a) := by
  let τ₀ := foldPBord q σ.toPBordSimplex a hnd
  have hmem : ∀ y ∈ τ₀.M, unfoldPoint q y ∈ σ.M ∧
      Gap (σ.I 0) a ((unfoldPoint q y).2.1 0) (unfoldPoint q y).2.2 ∧
        foldPoint q (unfoldPoint q y) = y := by
    rintro _ ⟨x, ⟨hx, hg⟩, rfl⟩
    rw [unfoldPoint_foldPoint]
    exact ⟨hx, hg, rfl⟩
  have hvert : ∀ (y : Total (r + 1) d l) (_ : y ∈ τ₀.M) (v : (Fin (r + 1) → ℝ) × (Fin d → ℝ)),
      v ∈ verticalSpace τ₀.M y ↔
        unfoldVertical q (unfoldPoint q y) v ∈ verticalSpace σ.M (unfoldPoint q y) :=
    fun y hy v => by
    obtain ⟨hx, hg, he⟩ := hmem y hy
    have h := mem_verticalSpace_foldSet (q := q) (σ := σ.toPBordSimplex) hx hg v
    rw [he] at h
    exact h
  let e : ∀ y : τ₀.M, verticalSpace τ₀.M y.1 ≃ₗ[ℝ] verticalSpace σ.M (unfoldPoint q y.1) := fun y =>
    { toFun := fun v => ⟨unfoldVertical q (unfoldPoint q y.1) v.1, (hvert y.1 y.2 v.1).1 v.2⟩
      map_add' := fun u v => Subtype.ext (Prod.ext (map_add _ _ _) (funext fun i => by
        refine Fin.cases ?_ (fun i => ?_) i
        · simp [unfoldVertical, mul_add]
        · simp [unfoldVertical]))
      map_smul' := fun c v => Subtype.ext (Prod.ext (map_smul _ _ _) (funext fun i => by
        refine Fin.cases ?_ (fun i => ?_) i
        · simp only [unfoldVertical, SetLike.val_smul, Prod.smul_fst, Prod.smul_snd,
            Fin.cons_zero, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
          ring
        · simp [unfoldVertical]))
      invFun := fun w => ⟨foldVertical q (unfoldPoint q y.1) w.1, (hvert y.1 y.2 _).2 (by
        rw [unfoldVertical_foldVertical]
        exact w.2)⟩
      left_inv := fun v => Subtype.ext (foldVertical_unfoldVertical _ _ _)
      right_inv := fun w => Subtype.ext (unfoldVertical_foldVertical _ _ _) }
  have hbound : ∀ y ∈ τ₀.M, y.1 q ∈ Set.Ioo (-(π / 2)) (π / 2) := by
    rintro _ ⟨x, -, rfl⟩
    show Fin.insertNth (α := fun _ => ℝ) q (squash (x.2.1 0)) x.1 q ∈ _
    rw [Fin.insertNth_apply_same]
    exact arctan_mem_Ioo _
  have hc : Continuous fun y : τ₀.M => unfoldPoint q y.1 := by
    have ht' : Continuous fun y : τ₀.M => tan (y.1.1 q) :=
      continuousOn_tan_Ioo.comp_continuous
        (((continuous_apply q).comp continuous_fst).comp continuous_subtype_val)
        fun y => hbound y.1 y.2
    have ht : Continuous fun y : τ₀.M => tan (y.1.1 q) + 1 / 2 := ht'.add continuous_const
    exact ((removeCoord q).continuous.comp (continuous_fst.comp continuous_subtype_val)).prodMk
      ((Continuous.finCons (A := fun _ => ℝ) ht
        ((continuous_fst.comp continuous_snd).comp continuous_subtype_val)).prodMk
        ((continuous_snd.comp continuous_snd).comp continuous_subtype_val))
  let τ : StrSimplex F E (r + 1) n d (fun i => K i.succ) l := StrSimplex.ofContinuous τ₀
    (fun y => σ.base ⟨unfoldPoint q y.1, (hmem y.1 y.2).1⟩)
    (σ.continuous_base.comp (Continuous.subtype_mk hc _))
    (fun y => (e y).trans (σ.triv ⟨unfoldPoint q y.1, (hmem y.1 y.2).1⟩))
    (by
      let χ : verticalBundle τ₀.M → verticalBundle σ.M := fun p =>
        ⟨(unfoldPoint q p.1.1, unfoldVertical q (unfoldPoint q p.1.1) p.1.2), (hmem _ p.2.1).1,
          (hvert _ p.2.1 _).1 p.2.2⟩
      have hπ : Continuous fun p : verticalBundle τ₀.M => unfoldPoint q p.1.1 :=
        hc.comp (Continuous.subtype_mk (continuous_fst.comp continuous_subtype_val) fun p => p.2.1)
      have hv : Continuous fun p : verticalBundle τ₀.M => p.1.2 :=
        continuous_snd.comp continuous_subtype_val
      have hχ : Continuous χ := Continuous.subtype_mk (hπ.prodMk
        (((removeCoord q).continuous.comp (continuous_fst.comp hv)).prodMk
          (Continuous.finCons (A := fun _ => ℝ) ((continuous_const.add
            ((((continuous_apply (0 : Fin (d + 1))).comp
              (continuous_fst.comp (continuous_snd.comp hπ))).sub continuous_const).pow 2)).mul
            ((continuous_apply q).comp (continuous_fst.comp hv)))
            (continuous_snd.comp hv)))) _
      exact σ.continuous_triv.comp hχ)
  have htot : ∀ p : verticalBundle τ.M, τ.total p = σ.total
      ⟨(unfoldPoint q p.1.1, unfoldVertical q (unfoldPoint q p.1.1) p.1.2), (hmem _ p.2.1).1,
        (hvert _ p.2.1 _).1 p.2.2⟩ := fun p => rfl
  have hkey : ∀ (x : Total r (d + 1) l) (w : (Fin r → ℝ) × (Fin (d + 1) → ℝ))
      (v : TotalSpace F E),
      ((((foldPoint q x).toInf,
          (extendZero (r + 1) (foldVertical q x w).1, (foldVertical q x w).2)),
          v) : GraphInf F E d l) = foldGraph q ((x.toInf, (extendZero r w.1, w.2)), v) :=
    fun x w v => Prod.ext (Prod.ext (toInf_foldPoint q x)
      (Prod.ext (extendZero_insertNth _ _ _) rfl)) rfl
  refine ⟨τ, rfl, ?_⟩
  ext z
  constructor
  · rintro ⟨p, rfl⟩
    obtain ⟨hx, hg, he⟩ := hmem _ p.2.1
    refine ⟨_, ⟨⟨⟨(unfoldPoint q p.1.1, unfoldVertical q (unfoldPoint q p.1.1) p.1.2), hx,
      (hvert _ p.2.1 _).1 p.2.2⟩, rfl⟩, hg⟩, ?_⟩
    refine (hkey _ _ _).symm.trans ?_
    simp only [he, foldVertical_unfoldVertical, htot]
  · rintro ⟨_, ⟨⟨u, rfl⟩, hg⟩, rfl⟩
    have hy : foldPoint q u.1.1 ∈ τ₀.M := ⟨u.1.1, ⟨u.2.1, hg⟩, rfl⟩
    have hu : foldVertical q u.1.1 u.1.2 ∈ verticalSpace τ₀.M (foldPoint q u.1.1) := by
      rw [hvert _ hy, unfoldPoint_foldPoint, unfoldVertical_foldVertical]
      exact u.2.2
    refine ⟨⟨(foldPoint q u.1.1, foldVertical q u.1.1 u.1.2), hy, hu⟩, ?_⟩
    refine Eq.trans ?_ (hkey _ _ _)
    refine Prod.ext rfl ?_
    show τ.total _ = σ.total u
    rw [htot]
    exact σ.total_congr (Prod.ext (unfoldPoint_foldPoint _ _)
      ((congrArg (unfoldVertical q · _) (unfoldPoint_foldPoint _ _)).trans
        (unfoldVertical_foldVertical _ _ _)))

/-- The fold of a structured family over a gap. -/
theorem exists_strSimplex_foldPart (p : ℕ) (σ : StrSimplex F E r n (d + 1) K l) (hnd : n ≤ d)
    (a : Fin (K 0)) :
    ∃ τ : StrSimplex F E (max r p + 1) n d (fun i => K i.succ) l,
      τ.I = (fun i : Fin d => σ.I i.succ) ∧
      τ.graphInf = foldGraph p '' (σ.graphInf ∩ gapSet (σ.I 0) a) := by
  obtain ⟨σ', hI, hG⟩ := StrSimplex.exists_graphInf_eq (le_max_left r p) σ
  obtain ⟨τ, hτI, hτG⟩ :=
    exists_strSimplex_foldPart_at ⟨p, Nat.lt_succ_of_le (le_max_right r p)⟩ σ' hnd a
  exact ⟨τ, hτI.trans (by rw [hI]), hτG.trans (by rw [hG, hI])⟩

end CobordismSingularities.Looping
