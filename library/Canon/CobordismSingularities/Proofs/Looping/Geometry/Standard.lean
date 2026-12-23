import Canon.CobordismSingularities.Proofs.Looping.Geometry.Gaps
import Canon.CobordismSingularities.Proofs.Looping.Geometry.Image
import Canon.Bordism.Higher.BordStrGamma
import Canon.Lemmas.Bordism.Higher.IntSimplex
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Families at the centres of standard gaps

A tuple of families in `d` directions indexed by the pairs of a gap and an index gives a tuple in
`d + 1` directions: the intervals of the new first direction are standard and the family of the
pair `(a, β)` becomes a part of the entry `β` with first time the centre of the gap `a`, the
positions unchanged.

## Main definitions

* `CobordismSingularities.Looping.stdIntervals k l`, `gapCentre a`: intervals and centres.
* `CobordismSingularities.Looping.consIntervals I₀ I`: intervals with a new first direction.
* `CobordismSingularities.Looping.liftGraph c`: the first time `c` put in.
* `CobordismSingularities.Looping.liftTuple q`: the tuple at the centres.

## Main results

* `CobordismSingularities.Looping.gap_stdIntervals`: centres are in their gaps.
* `CobordismSingularities.Looping.liftTuple_spatial`: naturality in the parameters.
-/

open HigherBord Bundle Function
open scoped ContDiff

noncomputable section

namespace CobordismSingularities.Looping

variable {k r d l l' : ℕ}

/-- The standard intervals `[2 j, 2 j + 1]`. -/
def stdIntervals (k l : ℕ) : IntSimplex k l where
  a j _ := 2 * (j : ℕ)
  b j _ := 2 * (j : ℕ) + 1
  smooth_a _ := ⟨fun _ => _, contDiff_const, fun _ => rfl⟩
  smooth_b _ := ⟨fun _ => _, contDiff_const, fun _ => rfl⟩
  lt _ _ := lt_add_one _
  a_mono i j h _ := by gcongr; exact h
  b_mono i j h _ := by gcongr; exact h

/-- The centre of a standard gap. -/
def gapCentre {k : ℕ} (a : Fin k) : ℝ := 2 * (a : ℕ) + 3 / 2

/-- The centre of a gap lies in it. -/
theorem gap_stdIntervals (a : Fin k) (s : ExtSimplex l) :
    Gap (stdIntervals k l) a (gapCentre a) s := by
  constructor <;> simp [stdIntervals, gapCentre] <;> linarith

/-- Intervals with those of a new first direction put in front. -/
def consIntervals {K : Fin (d + 1) → ℕ} (I₀ : IntSimplex (K 0) l)
    (I : ∀ i : Fin d, IntSimplex (K i.succ) l) : ∀ i, IntSimplex (K i) l :=
  Fin.cases (motive := fun i => IntSimplex (K i) l) I₀ I

/-- Putting in commutes with pulling back. -/
theorem consIntervals_spatial {K : Fin (d + 1) → ℕ} (I₀ : IntSimplex (K 0) l)
    (I : ∀ i : Fin d, IntSimplex (K i.succ) l) (f : Fin (l' + 1) → Fin (l + 1)) :
    (fun i => (consIntervals I₀ I i).spatial f) =
      consIntervals (I₀.spatial f) fun i => (I i).spatial f := by
  funext i
  cases i using Fin.cases <;> rfl

variable {X : Type} {F : Type} {E : X → Type}

/-- The first time `c` put into a triple, with vanishing first component of the vector. -/
def liftGraph (c : ℝ) (z : GraphInf F E d l) : GraphInf F E (d + 1) l :=
  (((z.1.1.1, Fin.cons c z.1.1.2.1, z.1.1.2.2), (z.1.2.1, Fin.cons 0 z.1.2.2)), z.2)

/-- Putting in the time commutes with the maps of parameters. -/
theorem preimage_map_liftGraph (f : Fin (l' + 1) → Fin (l + 1)) (c : ℝ)
    (G : Set (GraphInf F E d l)) :
    GraphInf.map f ⁻¹' (liftGraph c '' G) = liftGraph c '' (GraphInf.map f ⁻¹' G) := by
  ext z
  constructor
  · rintro ⟨y, hy, hyz⟩
    have hs : y.1.1.2.2 = ExtSimplex.map f z.1.1.2.2 := congrArg (fun q => q.1.1.2.2) hyz
    let y' : GraphInf F E d l' := (((y.1.1.1, y.1.1.2.1, z.1.1.2.2), y.1.2), y.2)
    have hy' : GraphInf.map f y' = y :=
      Prod.ext (Prod.ext (Prod.ext rfl (Prod.ext rfl hs.symm)) rfl) rfl
    refine ⟨y', show GraphInf.map f y' ∈ G from hy'.symm ▸ hy, ?_⟩
    exact Prod.ext (Prod.ext (Prod.ext (congrArg (fun q => q.1.1.1) hyz :)
      (Prod.ext (congrArg (fun q => q.1.1.2.1) hyz :) rfl)) (congrArg (fun q => q.1.2) hyz :))
        (congrArg Prod.snd hyz :)
  · rintro ⟨y, hy, rfl⟩
    exact ⟨_, hy, rfl⟩

variable [TopologicalSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)]
  [FiberBundle F E] [VectorBundle ℝ F E]

/-- The map putting the time `c` in front of the times. -/
def liftAmbient (c : ℝ) (e : Ambient r d l) : Ambient r (d + 1) l :=
  (e.1, Fin.cons c e.2.1, e.2.2)

/-- It is smooth. -/
theorem contDiff_liftAmbient (c : ℝ) :
    ContDiff ℝ ∞ (liftAmbient (r := r) (d := d) (l := l) c) := by
  refine contDiff_fst.prodMk (ContDiff.prodMk ?_ (contDiff_snd.comp contDiff_snd))
  refine contDiff_pi.2 fun i => ?_
  cases i using Fin.cases with
  | zero => simpa using contDiff_const
  | succ i =>
    simpa [Function.comp_def] using (contDiff_apply ℝ ℝ i).comp (contDiff_fst.comp contDiff_snd)

/-- Its derivative puts in `0`. -/
theorem fderiv_liftAmbient (c : ℝ) (x e : Ambient r d l) :
    fderiv ℝ (liftAmbient c) x e = (e.1, Fin.cons 0 e.2.1, e.2.2) := by
  let L : Ambient r d l →L[ℝ] Ambient r (d + 1) l :=
    (ContinuousLinearMap.fst ℝ _ _).prod
      ((ContinuousLinearMap.pi (φ := fun _ : Fin (d + 1) => ℝ) (Fin.cases 0 fun i =>
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i).comp
        ((ContinuousLinearMap.fst ℝ (Fin d → ℝ) (Fin (l + 1) → ℝ)).comp
          (ContinuousLinearMap.snd ℝ (Fin r → ℝ) _)))).prod
        ((ContinuousLinearMap.snd ℝ (Fin d → ℝ) (Fin (l + 1) → ℝ)).comp
          (ContinuousLinearMap.snd ℝ _ _)))
  have h : HasFDerivAt (liftAmbient (r := r) (d := d) (l := l) c) L x := by
    have he : liftAmbient (r := r) (d := d) (l := l) c =
        fun e => L e + (0, Fin.cons c 0, 0) := funext fun e =>
      Prod.ext (add_zero e.1).symm (Prod.ext (funext fun i => by
        cases i using Fin.cases <;> simp [L, liftAmbient]) (add_zero e.2.2).symm)
    rw [he]
    exact L.hasFDerivAt.add_const _
  rw [h.fderiv]
  refine Prod.ext rfl (Prod.ext (funext fun i => ?_) rfl)
  cases i using Fin.cases <;> simp [L]

/-- A simplex in `d` directions at the time `c` of a gap of new first intervals, as a simplex in
`d + 1` directions. -/
theorem exists_strSimplex_lift {n : ℕ} {K : Fin (d + 1) → ℕ}
    (σ : StrSimplex F E r n d (fun i => K i.succ) l) (I₀ : IntSimplex (K 0) l) {c : ℝ}
    {a : Fin (K 0)} (hc : ∀ s, Gap I₀ a c s) :
    ∃ τ : StrSimplex F E r n (d + 1) K l,
      τ.I = consIntervals I₀ σ.I ∧ τ.graphInf = liftGraph c '' σ.graphInf := by
  have hΨ := contDiff_liftAmbient (r := r) (d := d) (l := l) c
  have hinj : Injective (imagePoint (liftAmbient (r := r) (d := d) (l := l) c)) := fun x y h =>
    Prod.ext (congrArg (fun z => z.1) h)
      (Prod.ext (Fin.cons_right_injective (α := fun _ => ℝ) c (congrArg (fun z => z.2.1) h))
        (congrArg (fun z => z.2.2) h))
  have hvec : ∀ (x : Total r d l) (u : (Fin r → ℝ) × (Fin d → ℝ)),
      imageVec (liftAmbient c) x u = (u.1, Fin.cons 0 u.2) := fun x u => by
    rw [imageVec_apply, fderiv_liftAmbient]
  have htail : Continuous fun q : (Fin (d + 1) → ℝ) × ExtSimplex l =>
      ((fun i => q.1 i.succ, q.2) : (Fin d → ℝ) × ExtSimplex l) :=
    (continuous_pi fun i => (continuous_apply _).comp continuous_fst).prodMk continuous_snd
  obtain ⟨τ, hI, -, hG⟩ := exists_strSimplex_image σ (P := σ.M) isOpen_univ
    (Set.inter_univ _).symm hΨ (fun _ => rfl) hinj.injOn (fun x _ e e' h => by
      rw [fderiv_liftAmbient, fderiv_liftAmbient] at h
      exact Prod.ext (congrArg (fun z => z.1) h)
        (Prod.ext (Fin.cons_right_injective (α := fun _ => ℝ) (0 : ℝ)
          (congrArg (fun z => z.2.1) h)) (congrArg (fun z => z.2.2) h)))
    (consIntervals I₀ σ.I) (fun x hx i => by
      cases i using Fin.cases with
      | zero =>
        obtain ⟨h1, h2⟩ := (hc x.2.2).mem_box
        exact ⟨(I₀.lt 0 _).trans h1, h2.trans (I₀.lt _ _)⟩
      | succ i =>
        exact σ.subset_box x hx i)
    (σ.isBounded.subset (by
      rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x, hx, rfl⟩))
    (fun K hK hKc => by
      have h : σ.M ∩ imagePoint (liftAmbient c) ⁻¹' (Prod.snd ⁻¹' K) =
          σ.M ∩ Prod.snd ⁻¹' ((fun q => ((fun i => q.1 i.succ, q.2) :
            (Fin d → ℝ) × ExtSimplex l)) '' K) ∩
            imagePoint (liftAmbient c) ⁻¹' (Prod.snd ⁻¹' K) :=
        Set.ext fun x => ⟨fun h => ⟨⟨h.1, _, h.2, Prod.ext (funext fun i => rfl) rfl⟩, h.2⟩,
          fun h => ⟨h.1.1, h.2⟩⟩
      rw [h]
      refine (σ.proper _ ?_ (hKc.image htail)).inter_right
        (hKc.isClosed.preimage (continuous_snd.comp (continuous_imagePoint hΨ)))
      rintro _ ⟨q, hq, rfl⟩ i
      exact hK hq i.succ)
    (fun i j x hx h1 h2 => by
      cases i using Fin.cases with
      | zero => exact absurd ⟨h1, h2⟩ ((hc x.2.2).not_mem j)
      | succ i =>
        let q : ({a : Fin d // i ≤ a} → ℝ) × (Fin (l + 1) → ℝ) →ₗ[ℝ]
            ({a : Fin (d + 1) // i.succ ≤ a} → ℝ) × (Fin (l + 1) → ℝ) :=
          (LinearMap.pi fun a => (LinearMap.proj (⟨a.1.pred (ne_of_gt
            (lt_of_lt_of_le (Fin.succ_pos i) a.2)), Fin.succ_le_succ_iff.1
              ((Fin.succ_pred _ _).symm ▸ a.2)⟩ : {a : Fin d // i ≤ a})).comp
                (LinearMap.fst ℝ _ _)).prod (LinearMap.snd ℝ _ _)
        have hq : (cutProj r (d + 1) l i.succ).comp
            (fderiv ℝ (liftAmbient c) x.toAmbient).toLinearMap = q.comp (cutProj r d l i) := by
          refine LinearMap.ext fun e => Prod.ext (funext fun a => ?_) ?_
          · show (fderiv ℝ (liftAmbient c) x.toAmbient e).2.1 a.1 =
              e.2.1 (a.1.pred (ne_of_gt (lt_of_lt_of_le (Fin.succ_pos i) a.2)))
            rw [fderiv_liftAmbient]
            conv_lhs => rw [← Fin.succ_pred a.1 (ne_of_gt (lt_of_lt_of_le (Fin.succ_pos i) a.2))]
            simp only [Fin.cons_succ]
          · show (fderiv ℝ (liftAmbient c) x.toAmbient e).2.2 = e.2.2
            rw [fderiv_liftAmbient]
        rw [hq]
        refine (σ.cut_submersive i j x hx h1 h2).mono q (fun w hw => ?_) fun w hw =>
          ⟨Submodule.mem_top, hw.2⟩
        refine ⟨(fun a => w.1 ⟨a.1.succ, Fin.succ_le_succ_iff.2 a.2⟩, w.2),
          ⟨Submodule.mem_top, hw.2⟩, Prod.ext (funext fun a => ?_) rfl⟩
        exact congrArg w.1 (Subtype.ext
          (Fin.succ_pred a.1 (ne_of_gt (lt_of_lt_of_le (Fin.succ_pos i) a.2)))))
    (liftGraph c) (fun x _ u _ v => by
      rw [hvec]
      rfl)
  refine ⟨τ, hI, hG.trans (congrArg (liftGraph c '' ·) ?_)⟩
  refine Set.inter_eq_left.2 ?_
  rintro _ ⟨q, rfl⟩
  exact ⟨_, q.2.1, rfl⟩

variable {n j : ℕ} {K : Fin (d + 1) → ℕ}

/-- The union over the gaps of the entries of a tuple, each at the centre of its gap. -/
def liftSet (q : Fin (K 0 * j) → Set (GraphInf F E d l)) (β : Fin j) :
    Set (GraphInf F E (d + 1) l) :=
  ⋃ a : Fin (K 0), liftGraph (gapCentre a) '' q (finProdFinEquiv (a, β))

/-- The families at the centres are the entries of a tuple. -/
theorem isTuple_lift (q : StableStrTuple F E n d (K 0 * j) (fun i => K i.succ) l) :
    (∃ r : ℕ, ∀ β : Fin j, ∃ σ : StrSimplex F E r n (d + 1) K l,
        σ.I = consIntervals (stdIntervals (K 0) l) q.1.1 ∧ σ.graphInf = liftSet q.1.2 β) ∧
      Pairwise (Function.onFun Disjoint fun β => GraphInf.support F E (liftSet q.1.2 β)) := by
  obtain ⟨⟨r, hr⟩, hdisj⟩ := q.2
  refine ⟨⟨r, fun β => ?_⟩, fun β β' hne => Set.disjoint_left.2 ?_⟩
  · have hex : ∀ a : Fin (K 0), ∃ τ : StrSimplex F E r n (d + 1) K l,
        τ.I = consIntervals (stdIntervals (K 0) l) q.1.1 ∧
          τ.graphInf = liftGraph (gapCentre a) '' q.1.2 (finProdFinEquiv (a, β)) := by
      intro a
      obtain ⟨σ, hI, hG⟩ := hr (finProdFinEquiv (a, β))
      obtain ⟨τ, hτI, hτG⟩ := exists_strSimplex_lift σ (stdIntervals (K 0) l)
        (fun s => gap_stdIntervals a s)
      exact ⟨τ, hτI.trans (by rw [hI]), hτG.trans (by rw [hG])⟩
    choose τ hI hG using hex
    have htime : ∀ a, ∀ x ∈ (τ a).M, x.2.1 0 = gapCentre a := by
      intro a x hx
      have hm : x.toInf ∈ (fun z : GraphInf F E (d + 1) l => z.1.1) '' (τ a).graphInf := by
        rw [(τ a).image_graphInf]
        exact ⟨x, hx, rfl⟩
      rw [hG] at hm
      obtain ⟨_, ⟨z, -, rfl⟩, he⟩ := hm
      exact (congrFun (congrArg (fun y => y.2.1) he) 0).symm
    obtain ⟨σ, hσI, hσG⟩ := StrSimplex.exists_iUnion_graphInf _ τ hI fun a a' ha =>
      Set.disjoint_left.2 fun x hx hx' => ha (Fin.ext (by
        have h := (htime a x hx).symm.trans (htime a' x hx')
        simp only [gapCentre] at h
        exact_mod_cast (by linarith : ((a : ℕ) : ℝ) = (a' : ℕ))))
    exact ⟨σ, hσI, hσG.trans (Set.iUnion_congr hG)⟩
  simp only [liftSet, GraphInf.support, Set.image_iUnion, Set.mem_iUnion]
  rintro y ⟨a, _, ⟨z, hz, rfl⟩, rfl⟩ ⟨a', _, ⟨z', hz', rfl⟩, he⟩
  have hs := congrArg (fun y => y.2.2) he
  have ht : Fin.cons (gapCentre a') z'.1.1.2.1 =
      (Fin.cons (gapCentre a) z.1.1.2.1 : Fin (d + 1) → ℝ) := congrArg (fun y => y.2.1) he
  refine Set.disjoint_left.1 (hdisj (fun h => hne
    (congrArg Prod.snd (finProdFinEquiv.injective h)))) ⟨z, hz, rfl⟩
      (⟨z', hz', ?_⟩ : z.1.1 ∈ GraphInf.support F E (q.1.2 (finProdFinEquiv (a', β'))))
  exact Prod.ext (congrArg (fun y => y.1) he :) (Prod.ext
    (funext fun i => by simpa using congrFun ht i.succ) hs)

/-- The tuple with the entries of `q` at the centres of standard gaps. -/
def liftTuple (q : StableStrTuple F E n d (K 0 * j) (fun i => K i.succ) l) :
    StableStrTuple F E n (d + 1) j K l :=
  ⟨(consIntervals (stdIntervals (K 0) l) q.1.1, liftSet q.1.2), isTuple_lift q⟩

/-- It is natural in the parameters. -/
theorem liftTuple_spatial (f : Fin (l' + 1) → Fin (l + 1))
    (q : StableStrTuple F E n d (K 0 * j) (fun i => K i.succ) l) :
    (liftTuple q).spatial f = liftTuple (q.spatial f) := by
  refine Subtype.ext (Prod.ext (consIntervals_spatial _ _ f) (funext fun β => ?_))
  show GraphInf.map f ⁻¹' (⋃ a, _) = ⋃ a, _
  rw [Set.preimage_iUnion]
  exact Set.iUnion_congr fun a => preimage_map_liftGraph f _ _

end CobordismSingularities.Looping
