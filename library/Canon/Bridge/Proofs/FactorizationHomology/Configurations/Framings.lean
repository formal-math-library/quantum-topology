/-
Motions of framed points of the plane up to full turns.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Configurations.PlaneTuples
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Topology.Homotopy.Product

/-!
# Motions of framed points of the plane

A framing of a tuple is a nonzero complex number at each point.  A path of framings is the
exponential of a path of logarithms, so a functor on the fundamental groupoid of framed tuples that
sends the full turns of neighbours and the full turn of each framing to identities sees only the
ends of a path.

## Main definitions

* `FactorizationHomology.Bridge.FramedTuple`
* `FactorizationHomology.Bridge.framingTurn`: the full turn of one framing.

## Main results

* `FactorizationHomology.Bridge.map_eq_of_turns`
-/

open CategoryTheory Set Topology
open Canon Canon.HalfPlaneTuple
open scoped unitInterval

noncomputable section

namespace FactorizationHomology.Bridge

/-- Framings of `r` points. -/
abbrev Framing (r : ℕ) : Type :=
  {a : Fin r → ℂ // ∀ i, a i ≠ 0}

/-- Tuples of distinct points of the plane with a framing at each. -/
abbrev FramedTuple (r : ℕ) : Type :=
  PlaneTuple r × Framing r

variable {r : ℕ}

/-- The framing by `1`. -/
def oneFraming (r : ℕ) : Framing r :=
  ⟨fun _ => 1, fun _ => one_ne_zero⟩

/-- The exponential path between two framings with logarithms `u` and `v`. -/
def expPath {a b : Framing r} (u v : Fin r → ℂ) (ha : ∀ i, Complex.exp (u i) = a.1 i)
    (hb : ∀ i, Complex.exp (v i) = b.1 i) : Path a b where
  toFun t := ⟨fun i => Complex.exp (AffineMap.lineMap (u i) (v i) (t : ℝ)),
    fun _ => Complex.exp_ne_zero _⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    simp only [AffineMap.lineMap_apply_module]
    fun_prop
  source' := Subtype.ext (funext fun i => by simp [ha])
  target' := Subtype.ext (funext fun i => by simp [hb])

theorem expPath_apply {a b : Framing r} (u v : Fin r → ℂ) (ha : ∀ i, Complex.exp (u i) = a.1 i)
    (hb : ∀ i, Complex.exp (v i) = b.1 i) (t : I) (i : Fin r) :
    (expPath u v ha hb t).1 i = Complex.exp (AffineMap.lineMap (u i) (v i) (t : ℝ)) :=
  rfl

/-- The framing with given logarithms. -/
def expFraming (r : ℕ) : C(Fin r → ℂ, Framing r) :=
  ⟨fun u => ⟨fun i => Complex.exp (u i), fun _ => Complex.exp_ne_zero _⟩,
    (continuous_pi fun i => Complex.continuous_exp.comp (continuous_apply i)).subtype_mk _⟩

theorem homotopic_of_lift {u v : Fin r → ℂ} (γ δ : Path u v) :
    (γ.map (expFraming r).continuous).Homotopic (δ.map (expFraming r).continuous) := by
  have := (convex_univ (𝕜 := ℝ) (E := Fin r → ℂ)).contractibleSpace ⟨0, mem_univ _⟩
  have : ContractibleSpace (Fin r → ℂ) :=
    (Homeomorph.Set.univ (Fin r → ℂ)).symm.contractibleSpace
  exact (SimplyConnectedSpace.paths_homotopic γ δ).map (expFraming r)

theorem pathClass_expPath_trans {a b c : Framing r} {u v w : Fin r → ℂ}
    (ha : ∀ i, Complex.exp (u i) = a.1 i) (hb : ∀ i, Complex.exp (v i) = b.1 i)
    (hc : ∀ i, Complex.exp (w i) = c.1 i) :
    pathClass (expPath u v ha hb) ≫ pathClass (expPath v w hb hc) =
      pathClass (expPath u w ha hc) := by
  obtain rfl : expFraming r u = a := Subtype.ext (funext ha)
  obtain rfl : expFraming r v = b := Subtype.ext (funext hb)
  obtain rfl : expFraming r w = c := Subtype.ext (funext hc)
  have hseg : ∀ (u v : Fin r → ℂ) hu hv,
      expPath u v hu hv = (Path.segment u v).map (expFraming r).continuous := fun u v hu hv =>
    Path.ext (funext fun t => Subtype.ext (funext fun i => by
      rw [expPath_apply]
      show _ = Complex.exp ((Path.segment u v t) i)
      simp [AffineMap.lineMap_apply_module]))
  rw [hseg, hseg, hseg, ← pathClass_trans, ← Path.map_trans]
  exact pathClass_eq (homotopic_of_lift _ _)

theorem pathClass_expPath_self {a : Framing r} {u : Fin r → ℂ}
    (ha : ∀ i, Complex.exp (u i) = a.1 i) : pathClass (expPath u u ha ha) = 𝟙 _ := by
  rw [← pathClass_refl]
  congr 1
  exact Path.ext (funext fun t => Subtype.ext (funext fun i => by rw [expPath_apply]; simp [ha]))

theorem pathClass_eq_of_lift {a b : Framing r} (p : Path a b) {u v : Fin r → ℂ} (γ : Path u v)
    (ha : ∀ i, Complex.exp (u i) = a.1 i) (hb : ∀ i, Complex.exp (v i) = b.1 i)
    (h : ∀ t i, Complex.exp (γ t i) = (p t).1 i) : pathClass p = pathClass (expPath u v ha hb) := by
  obtain rfl : expFraming r u = a := Subtype.ext (funext ha)
  obtain rfl : expFraming r v = b := Subtype.ext (funext hb)
  have e1 : p = γ.map (expFraming r).continuous :=
    Path.ext (funext fun t => Subtype.ext (funext fun i => (h t i).symm))
  have e2 : expPath u v ha hb = (Path.segment u v).map (expFraming r).continuous :=
    Path.ext (funext fun t => Subtype.ext (funext fun i => by
      rw [expPath_apply]
      show _ = Complex.exp ((Path.segment u v t) i)
      simp [AffineMap.lineMap_apply_module]))
  rw [e1, e2]
  exact pathClass_eq (homotopic_of_lift _ _)

/-- Every path of framings is exponential up to homotopy. -/
theorem exists_expPath {a b : Framing r} (p : Path a b) :
    ∃ (u v : Fin r → ℂ) (ha : ∀ i, Complex.exp (u i) = a.1 i)
      (hb : ∀ i, Complex.exp (v i) = b.1 i), pathClass p = pathClass (expPath u v ha hb) := by
  let γ : Fin r → C(I, {z : ℂ // z ≠ 0}) := fun i =>
    ⟨fun t => ⟨(p t).1 i, (p t).2 i⟩,
      (((continuous_apply i).comp continuous_subtype_val).comp p.continuous).subtype_mk _⟩
  have h0 : ∀ i, γ i 0 = ⟨Complex.exp (Complex.log (a.1 i)), Complex.exp_ne_zero _⟩ := fun i =>
    Subtype.ext (by simp [γ, Complex.exp_log (a.2 i)])
  set Γ : C(I, Fin r → ℂ) :=
    ⟨fun t i => Complex.isCoveringMap_exp.liftPath (γ i) _ (h0 i) t,
      continuous_pi fun i => (Complex.isCoveringMap_exp.liftPath (γ i) _ (h0 i)).continuous⟩
  have hΓ : ∀ t i, Complex.exp (Γ t i) = (p t).1 i := fun t i =>
    congrArg Subtype.val (congrFun (Complex.isCoveringMap_exp.liftPath_lifts (γ i) _ (h0 i)) t)
  have ha : ∀ i, Complex.exp (Γ 0 i) = a.1 i := fun i => by simp [hΓ]
  have hb : ∀ i, Complex.exp (Γ 1 i) = b.1 i := fun i => by simp [hΓ]
  exact ⟨Γ 0, Γ 1, ha, hb, pathClass_eq_of_lift p ⟨Γ, rfl, rfl⟩ ha hb hΓ⟩

/-- The full turn of the framing `i`. -/
def framingTurn (i : Fin r) : Path (oneFraming r) (oneFraming r) :=
  expPath 0 (Pi.single i (2 * Real.pi * Complex.I)) (fun _ => by simp [oneFraming]) fun j => by
    rcases eq_or_ne j i with rfl | h <;> simp [oneFraming, Complex.exp_two_pi_mul_I, *]

variable {C : Type*} [Category C]

/-- A functor that sends the full turn of each framing to the identity does not tell apart paths
of framings with the same ends. -/
theorem map_eq_of_framingTurns (G : FundamentalGroupoid (Framing r) ⥤ C)
    (hturn : ∀ i, G.map (pathClass (framingTurn i)) = 𝟙 (G.obj ⟨oneFraming r⟩))
    {x y : FundamentalGroupoid (Framing r)} (f g : x ⟶ y) : G.map f = G.map g := by
  set one := oneFraming r
  have h1 : ∀ i, Complex.exp ((0 : Fin r → ℂ) i) = one.1 i := fun i => by simp [one, oneFraming]
  -- the periods along which the exponential paths are sent to identities
  set good : (Fin r → ℂ) → Prop := fun k => ∃ hk : ∀ i, Complex.exp (k i) = one.1 i,
    G.map (pathClass (expPath 0 k h1 hk)) = 𝟙 (G.obj ⟨one⟩)
  have hadd : ∀ k l, good k → good l → good (k + l) := fun k l ⟨hk, hk'⟩ ⟨hl, hl'⟩ => by
    have hkl : ∀ i, Complex.exp ((k + l) i) = one.1 i := fun i => by
      simp [Complex.exp_add, hk i, hl i, one, oneFraming]
    refine ⟨hkl, ?_⟩
    have e : expPath k (k + l) hk hkl = expPath 0 l h1 hl :=
      Path.ext (funext fun t => Subtype.ext (funext fun i => by
        rw [expPath_apply, expPath_apply]
        simp [AffineMap.lineMap_apply_module', Complex.exp_add, hk i, one, oneFraming]))
    rw [← pathClass_expPath_trans h1 hk hkl, G.map_comp, hk', Category.id_comp, e, hl']
  have hneg : ∀ k, good k → good (-k) := fun k ⟨hk, hk'⟩ => by
    have hkn : ∀ i, Complex.exp ((-k) i) = one.1 i := fun i => by
      simp [Complex.exp_neg, hk i, one, oneFraming]
    refine ⟨hkn, ?_⟩
    have e : expPath (-k) 0 hkn h1 = expPath 0 k h1 hk :=
      Path.ext (funext fun t => Subtype.ext (funext fun i => by
        have e' : AffineMap.lineMap ((-k) i) (0 : ℂ) (t : ℝ) =
            AffineMap.lineMap (0 : ℂ) (k i) (t : ℝ) - k i := by
          simp [AffineMap.lineMap_apply_module]
          ring
        rw [expPath_apply, expPath_apply, Pi.zero_apply, e', Complex.exp_sub, hk i]
        simp [one, oneFraming]))
    calc G.map (pathClass (expPath 0 (-k) h1 hkn))
        = G.map (pathClass (expPath 0 (-k) h1 hkn)) ≫ G.map (pathClass (expPath (-k) 0 hkn h1)) := by
          rw [e, hk', Category.comp_id]
      _ = 𝟙 _ := by rw [← G.map_comp, pathClass_expPath_trans, pathClass_expPath_self, G.map_id]
  let P : AddSubgroup (Fin r → ℂ) :=
    { carrier := {k | good k}
      zero_mem' := ⟨h1, by rw [pathClass_expPath_self, G.map_id]⟩
      add_mem' := hadd _ _
      neg_mem' := hneg _ }
  have hperiod : ∀ k : Fin r → ℂ, (∀ i, Complex.exp (k i) = 1) → k ∈ P := fun k hk => by
    choose n hn using fun i => Complex.exp_eq_one_iff.1 (hk i)
    rw [← Finset.univ_sum_single k]
    refine P.sum_mem fun i _ => ?_
    rw [hn i, ← zsmul_eq_mul, Pi.single_smul]
    exact P.zsmul_mem ⟨fun j => by
      rcases eq_or_ne j i with rfl | h <;> simp [one, oneFraming, Complex.exp_two_pi_mul_I, *],
      hturn i⟩ _
  have hloop : ∀ {a : Framing r} (p : Path a a), G.map (pathClass p) = 𝟙 _ := by
    intro a p
    obtain ⟨u, v, hu, hv, hp⟩ := exists_expPath p
    obtain ⟨hk, hk'⟩ := hperiod (v - u) fun i => by
      simp [Complex.exp_sub, hu i, hv i, a.2 i]
    have e : expPath (v - u) v hk hv = expPath 0 u h1 hu :=
      Path.ext (funext fun t => Subtype.ext (funext fun i => by
        have hi := hk i
        have e' : AffineMap.lineMap ((v - u) i) (v i) (t : ℝ) =
            (v - u) i + AffineMap.lineMap (0 : ℂ) (u i) (t : ℝ) := by
          simp [AffineMap.lineMap_apply_module]
          ring
        rw [expPath_apply, expPath_apply, Pi.zero_apply, e', Complex.exp_add, hi]
        simp [one, oneFraming]))
    rw [hp, ← pathClass_expPath_trans hu h1 hv, ← pathClass_expPath_trans h1 hk hv, e, G.map_comp,
      G.map_comp, hk', Category.id_comp, ← G.map_comp, pathClass_expPath_trans,
      pathClass_expPath_self, G.map_id]
  induction f using Quotient.inductionOn with | _ p => ?_
  induction g using Quotient.inductionOn with | _ q => ?_
  have h : G.map (pathClass p) ≫ G.map (pathClass q.symm) = 𝟙 _ :=
    (G.map_comp _ _).symm.trans (hloop (p.trans q.symm))
  rw [pathClass_symm, Groupoid.inv_eq_inv, Functor.map_inv, IsIso.comp_inv_eq,
    Category.id_comp] at h
  exact h

/-- The points `z` with any framing. -/
def withPoints (z : PlaneTuple r) : C(Framing r, FramedTuple r) :=
  ⟨fun a => (z, a), continuous_const.prodMk continuous_id⟩

/-- The framing `a` at any points. -/
def withFraming (a : Framing r) : C(PlaneTuple r, FramedTuple r) :=
  ⟨fun z => (z, a), continuous_id.prodMk continuous_const⟩

theorem pathClass_prod {z z' : PlaneTuple r} {a a' : Framing r} (p : Path z z') (q : Path a a') :
    pathClass (p.prod q) =
      pathClass (p.map (withFraming a).continuous) ≫ pathClass (q.map (withPoints z').continuous) ∧
    pathClass (p.prod q) =
      pathClass (q.map (withPoints z).continuous) ≫ pathClass (p.map (withFraming a').continuous) := by
  constructor
  · refine Eq.trans (pathClass_eq ?_) (pathClass_trans (p.prod (Path.refl a)) ((Path.refl z').prod q))
    rw [Path.trans_prod_eq_prod_trans]
    exact ⟨Path.Homotopic.prodHomotopy (Path.Homotopy.transRefl p).symm
      (Path.Homotopy.reflTrans q).symm⟩
  · refine Eq.trans (pathClass_eq ?_) (pathClass_trans ((Path.refl z).prod q) (p.prod (Path.refl a')))
    rw [Path.trans_prod_eq_prod_trans]
    exact ⟨Path.Homotopic.prodHomotopy (Path.Homotopy.reflTrans p).symm
      (Path.Homotopy.transRefl q).symm⟩

/-- The tuples of the plane are joined to every standard tuple. -/
theorem nonempty_path (z : PlaneTuple r) :
    Nonempty (Path z (planeInclusion r (standard 1))) := by
  obtain ⟨B, hB⟩ : ∃ B : ℝ, ∀ i, 0 < (z.1 i).im + B :=
    ⟨‖z.1‖ + 1, fun i => by
      have := abs_le.1 ((Complex.abs_im_le_norm _).trans (norm_le_pi_norm z.1 i))
      linarith⟩
  let w : HalfPlaneTuple r := ⟨(raise z B).1, (raise z B).2, fun i => by simpa [raise] using hB i⟩
  exact ⟨((raisePath z B).trans
    (((layerPath w (standard 1)).map (planeInclusion r).continuous).cast
      (show raise z B = planeInclusion r w from rfl) rfl))⟩

/-- A functor that sends the full turns of neighbours and the full turn of each framing to
identities does not tell apart paths of framed tuples with the same ends. -/
theorem map_eq_of_turns (F : FundamentalGroupoid (FramedTuple r) ⥤ C)
    (hfull : ∀ (ν : Equiv.Perm (Fin r)) (m m' : Fin r) (hm : (m' : ℕ) = m + 1),
      (FundamentalGroupoid.map (planeInclusion r) ⋙
          FundamentalGroupoid.map (withFraming (oneFraming r)) ⋙ F).map
          (pathClass (halfTurn ν m m' hm)) ≫
        (FundamentalGroupoid.map (planeInclusion r) ⋙
          FundamentalGroupoid.map (withFraming (oneFraming r)) ⋙ F).map (pathClass
          ((halfTurn (ν * Equiv.swap m m') m m' hm).cast rfl (by simp [mul_assoc]))) =
        𝟙 ((FundamentalGroupoid.map (planeInclusion r) ⋙
          FundamentalGroupoid.map (withFraming (oneFraming r)) ⋙ F).obj ⟨standard ν⟩))
    (hframe : ∀ i, (FundamentalGroupoid.map (withPoints (planeInclusion r (standard 1))) ⋙ F).map
      (pathClass (framingTurn i)) = 𝟙 _)
    {x y : FundamentalGroupoid (FramedTuple r)} (f g : x ⟶ y) : F.map f = F.map g := by
  induction f using Quotient.inductionOn with | _ p => ?_
  induction g using Quotient.inductionOn with | _ q => ?_
  -- paths of the framings alone at any points
  have hR : ∀ (z : PlaneTuple r) {a a' : Framing r} (u v : Path a a'),
      F.map (pathClass (u.map (withPoints z).continuous)) =
        F.map (pathClass (v.map (withPoints z).continuous)) := fun z a a' u v => by
    obtain ⟨w⟩ := nonempty_path z
    refine (cancel_mono (F.map (pathClass (w.map (withFraming a').continuous)))).1 ?_
    have hu := (F.map_comp _ _).symm.trans ((congrArg F.map
      ((pathClass_prod w u).2.symm.trans (pathClass_prod w u).1)).trans (F.map_comp _ _))
    have hv := (F.map_comp _ _).symm.trans ((congrArg F.map
      ((pathClass_prod w v).2.symm.trans (pathClass_prod w v).1)).trans (F.map_comp _ _))
    refine hu.trans (Eq.trans ?_ hv.symm)
    exact congrArg _ (map_eq_of_framingTurns
      (FundamentalGroupoid.map (withPoints (planeInclusion r (standard 1))) ⋙ F) hframe
      (pathClass u) (pathClass v))
  -- paths of the points alone at any framing
  have hL : ∀ (a : Framing r) {z z' : PlaneTuple r} (u v : Path z z'),
      F.map (pathClass (u.map (withFraming a).continuous)) =
        F.map (pathClass (v.map (withFraming a).continuous)) := fun a z z' u v => by
    let w : Path a (oneFraming r) :=
      expPath (fun i => Complex.log (a.1 i)) 0 (fun i => Complex.exp_log (a.2 i))
        fun i => by simp [oneFraming]
    refine (cancel_mono (F.map (pathClass (w.map (withPoints z').continuous)))).1 ?_
    have hu := (F.map_comp _ _).symm.trans ((congrArg F.map
      ((pathClass_prod u w).1.symm.trans (pathClass_prod u w).2)).trans (F.map_comp _ _))
    have hv := (F.map_comp _ _).symm.trans ((congrArg F.map
      ((pathClass_prod v w).1.symm.trans (pathClass_prod v w).2)).trans (F.map_comp _ _))
    refine hu.trans (Eq.trans ?_ hv.symm)
    exact congrArg _ (map_eq_of_planeFullTurns
      (FundamentalGroupoid.map (withFraming (oneFraming r)) ⋙ F) hfull (pathClass u) (pathClass v))
  have hsplit : ∀ {x y : FramedTuple r} (p : Path x y),
      pathClass p = pathClass ((p.map continuous_fst).prod (p.map continuous_snd)) := fun p => rfl
  show F.map (pathClass p) = F.map (pathClass q)
  rw [hsplit p, hsplit q]
  refine (congrArg F.map (pathClass_prod _ _).1).trans ((F.map_comp _ _).trans (Eq.trans ?_
    ((F.map_comp _ _).symm.trans (congrArg F.map (pathClass_prod _ _).1).symm)))
  exact congrArg₂ _ (hL _ _ _) (hR _ _ _)

end FactorizationHomology.Bridge

end
