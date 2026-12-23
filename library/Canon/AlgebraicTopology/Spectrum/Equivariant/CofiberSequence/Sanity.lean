import Canon.AlgebraicTopology.Spectrum.Equivariant.CofiberSequence
import Canon.AlgebraicTopology.Spectrum.Equivariant.HomotopyGroups.Sanity

/-!
# The connecting homomorphism of a homotopy fibre

The connecting map `∂ = i_* ∘ α⁻¹` sends `α c` to `i_* c`, is additive and natural, and makes the
sequence `π_{k+1}(X) → π_{k+1}(Y) → π_k(F(f)) → π_k(X)` exact; it is bijective when the source of
the morphism is a point; on the sphere prespectrum of a fixed plane it does not reverse the loop
coordinate.
-/

noncomputable section

open CategoryTheory OnePoint Topology unitInterval

namespace CoordinateFree.GPrespectrum

universe w u v

variable {G : Type w} [Group G] [TopologicalSpace G] {U : Type u} [NormedAddCommGroup U]
  [InnerProductSpace ℝ U] {𝒰 : GUniverse G U} {X Y : GPrespectrum.{w, u, v} 𝒰}
  {H : Subgroup G} {T : 𝒰.indexingSet} {n : ℕ}

/-- `∂ (α c) = i_* c`. -/
theorem homotopyFiber.connecting_loopMap (f : X ⟶ Y) (c : Y.loop.homotopyGroup H T n) :
    homotopyFiber.connecting H T n f (loopMap Y H T n c) =
      StableClasses.map (homotopyFiber.incl f (loopEval Y)) c :=
  congrArg (StableClasses.map (homotopyFiber.incl f (loopEval Y)))
    ((Equiv.ofBijective _ (loopMap_bijective Y H T n)).symm_apply_apply c)

/-- `i(ω)` is the path `t ↦ ω(q t)` over the base point, `q : [0,1] → S¹` increasing. -/
theorem homotopyFiber.incl_apply (f : X ⟶ Y) (W : 𝒰.indexingSet) (ω : Y.loop.space W) (t : I) :
    ((homotopyFiber.incl f (loopEval Y)).toHom.map W ω).1.1 t =
        (loopEval Y).map W (ω, circleQuot t) ∧
      ((homotopyFiber.incl f (loopEval Y)).toHom.map W ω).1.2 = X.base W :=
  ⟨rfl, rfl⟩

/-- `p_* ∘ ∂ = 0`: a class in the image of `∂` has a representative over the base point of `X`. -/
theorem homotopyFiber.connecting_over_base (f : X ⟶ Y) (y : Y.homotopyGroup H T (n + 1)) :
    ∃ (W : 𝒰.indexingSet) (g : (homotopyFiber f).SRep H T n W),
      homotopyFiber.connecting H T n f y = g.cls ∧ ∀ x, (g.toFun x).1.2 = X.base W := by
  obtain ⟨c, rfl⟩ := (loopMap_bijective Y H T n).surjective y
  rw [homotopyFiber.connecting_loopMap]
  induction c using Quot.ind with
  | mk g => exact ⟨g.1, g.2.map (homotopyFiber.incl f (loopEval Y)), rfl, fun _ => rfl⟩

/-- `∂` is additive. -/
theorem homotopyFiber.connecting_add (f : X ⟶ Y) (x y : Y.homotopyGroup H T (n + 2)) :
    homotopyFiber.connecting H T (n + 1) f (x + y) =
      homotopyFiber.connecting H T (n + 1) f x + homotopyFiber.connecting H T (n + 1) f y := by
  obtain ⟨a, rfl⟩ := (loopMap_bijective Y H T (n + 1)).surjective x
  obtain ⟨b, rfl⟩ := (loopMap_bijective Y H T (n + 1)).surjective y
  rw [← loopMap_add, homotopyFiber.connecting_loopMap, homotopyFiber.connecting_loopMap,
    homotopyFiber.connecting_loopMap, StableClasses.map_add]

/-- Reindexing the degree: for a line `L` fixed by the group with `T' = T ⊕ L`, the isomorphisms
`π(T', n + 1) ≅ π(T, n)` commute with `∂`, so `∂` depends on `n - dim T` only. -/
theorem homotopyFiber.connecting_lineEquiv {T' : 𝒰.indexingSet} (L : LineData T T') (f : X ⟶ Y)
    (y : Y.homotopyGroup H T' (n + 2)) :
    homotopyFiber.connecting H T n f (lineEquiv L (consFin (n + 1)) y) =
      lineEquiv L (consFin n) (homotopyFiber.connecting H T' (n + 1) f y) := by
  obtain ⟨c, rfl⟩ := (loopMap_bijective Y H T' (n + 1)).surjective y
  induction c using Quot.ind with | mk l => ?_
  obtain ⟨W, l⟩ := l
  show homotopyFiber.connecting H T n f (lineEquiv L (consFin (n + 1))
      (loopMap Y H T' (n + 1) l.cls)) =
    lineEquiv L (consFin n) (homotopyFiber.connecting H T' (n + 1) f
      (loopMap Y H T' (n + 1) l.cls))
  rw [homotopyFiber.connecting_loopMap]
  have e : lineEquiv L (consFin (n + 1)) (loopMap Y H T' (n + 1) l.cls) =
      loopMap Y H T n (l.lineJoin L (consFin n)).cls := by
    refine congrArg StableRep.cls (StableRep.ext (ContinuousMap.ext fun ⟨p, c⟩ => ?_))
    induction p using OnePoint.rec with
    | infty => exact (StableRep.map_infty _ _).trans (StableRep.map_infty _ _).symm
    | coe p =>
      let s : OnePoint ℝ := .some (L.e (psiSplit L.hT L.hTV l.le p).2)
      rw [StableRep.lineJoin_apply, consFin_apply]
      show (loopEval Y).map W (l.toFun (_, Fin.removeNth (Fin.last (n + 1))
            (Fin.cons s c : Fin (n + 2) → OnePoint ℝ)),
          (Fin.cons s c : Fin (n + 2) → OnePoint ℝ) (Fin.last (n + 1))) =
        (loopEval Y).map W ((l.lineJoin L (consFin n)).toFun (_, Fin.removeNth (Fin.last n) c),
          c (Fin.last n))
      rw [StableRep.lineJoin_apply, consFin_apply, Fin.removeNth_last, Fin.removeNth_last,
        ← Fin.succ_last, Fin.cons_succ]
      refine congrArg (fun z => (loopEval Y).map W (l.toFun (_, z), c (Fin.last n))) ?_
      exact funext fun i => Fin.cases rfl (fun _ => rfl) i
  rw [e, homotopyFiber.connecting_loopMap]
  refine congrArg StableRep.cls (StableRep.ext (ContinuousMap.ext fun ⟨p, c⟩ => ?_))
  induction p using OnePoint.rec with
  | infty => exact (StableRep.map_infty _ _).trans (StableRep.map_infty _ _).symm
  | coe p => rfl

/-- `Ωf : ΩX ⟶ ΩY`. -/
def loopHom (f : X ⟶ Y) : X.loop ⟶ Y.loop where
  toHom :=
    { map := fun W => ⟨fun ω => ⟨(f.toHom.map W).comp ω.1,
          (congrArg (f.toHom.map W) ω.2).trans (f.toHom.map_base W)⟩,
        ((ContinuousMap.continuous_postcomp _).comp continuous_subtype_val).subtype_mk _⟩
      map_base := fun W => Subtype.ext (ContinuousMap.ext fun _ => f.toHom.map_base W)
      map_structureMap := fun V W h p => Subtype.ext (ContinuousMap.ext fun s =>
        f.toHom.map_structureMap V W h (p.1.1 s, p.2)) }
  map_act W g ω := Subtype.ext (ContinuousMap.ext fun s => f.map_act W g (ω.1 s))

/-- `α` is natural. -/
theorem loopMap_map (f : X ⟶ Y) (c : X.loop.homotopyGroup H T n) :
    StableClasses.map f (loopMap X H T n c) =
      loopMap Y H T n (StableClasses.map (loopHom f) c) := by
  induction c using Quot.ind with | mk l => rfl

/-- The composite `∂ ∘ f_*` is zero: the sequence `π(X) → π(Y) → π(F(f))` is a complex. -/
theorem homotopyFiber.connecting_map (f : X ⟶ Y) (x : X.homotopyGroup H T (n + 1)) :
    ∃ (W : 𝒰.indexingSet) (h : T.1 ≤ W.1),
      homotopyFiber.connecting H T n f (StableClasses.map f x) =
        (StableRep.const (homotopyFiber f) H T _ (fun _ y => y) W h).cls := by
  obtain ⟨c, rfl⟩ := (loopMap_bijective X H T n).surjective x
  induction c using Quot.ind with | mk l => ?_
  obtain ⟨W, l⟩ := l
  refine ⟨W, l.le, ?_⟩
  show homotopyFiber.connecting H T n f (StableClasses.map f (loopMap X H T n l.cls)) = _
  rw [loopMap_map, homotopyFiber.connecting_loopMap]
  let Z := OnePoint ↥(W.1 ⊓ T.1ᗮ) × (Fin n → OnePoint ℝ)
  let μ : C((I × Z) × I, I) := ⟨fun x => ⟨x.2 * (1 - x.1.1), unitInterval.mul_mem x.2.2
      ⟨sub_nonneg.2 x.1.1.2.2, sub_le_self 1 x.1.1.2.1⟩⟩, by fun_prop⟩
  let ψ : C((I × Z) × I, X.space W) := (loopEvalMap X W).comp
    ⟨fun x => (l.toFun x.1.2, circleQuot (μ x)), (l.toFun.continuous.comp
      continuous_fst.snd).prodMk (circleQuot.continuous.comp μ.continuous)⟩
  have h0 : ∀ u : I × Z, ψ (u, 0) = X.base W := fun u => by
    have e : μ (u, 0) = 0 := Subtype.ext (by simp [μ])
    show (l.toFun u.2).1 (circleQuot (μ (u, 0))) = _
    rw [e, circleQuot_zero]
    exact (l.toFun u.2).2
  let E : C(I × Z, (homotopyFiber f).space W) :=
    ⟨fun u => ⟨(((f.toHom.map W).comp ψ).curry u, ψ (u, 1)),
        (congrArg (f.toHom.map W) (h0 u)).trans (f.toHom.map_base W), rfl⟩,
      ((((f.toHom.map W).comp ψ).curry.continuous).prodMk
        (ψ.continuous.comp (continuous_id.prodMk continuous_const))).subtype_mk _⟩
  have hb : ∀ (t : I) (z : Z), l.toFun z = X.loop.base W →
      E (t, z) = (homotopyFiber f).base W := fun t z hz => by
    have hψ : ∀ s, ψ ((t, z), s) = X.base W := fun s => by
      show (l.toFun z).1 _ = _
      rw [hz]; rfl
    exact Subtype.ext (Prod.ext (ContinuousMap.ext fun s =>
      (congrArg (f.toHom.map W) (hψ s)).trans (f.toHom.map_base W)) (hψ 1))
  refine StableRep.Homot.cls_eq ⟨E, fun z => ?_, fun p y => ?_, fun t y => hb t _ (l.map_infty y),
    fun t p y hy => hb t _ (l.map_base p y hy), fun t g hg p q y hq => ?_⟩
  · refine Subtype.ext (Prod.ext (ContinuousMap.ext fun s => ?_) ?_)
    · show f.toHom.map W ((l.toFun z).1 (circleQuot (μ ((0, z), s)))) = _
      rw [show μ ((0, z), s) = s from Subtype.ext (by simp [μ])]
      rfl
    · show (l.toFun z).1 (circleQuot (μ ((0, z), 1))) = X.base W
      rw [show μ ((0, z), 1) = 1 from Subtype.ext (by simp [μ]), circleQuot_one]
      exact (l.toFun z).2
  · refine Subtype.ext (Prod.ext (ContinuousMap.ext fun s => ?_) ?_)
    · show f.toHom.map W ((l.toFun _).1 (circleQuot (μ ((1, _), s)))) = Y.base W
      rw [show μ ((1, (.some p, y)), s) = 0 from Subtype.ext (by simp [μ]), circleQuot_zero,
        (l.toFun _).2, f.toHom.map_base]
    · show (l.toFun _).1 (circleQuot (μ ((1, _), 1))) = X.base W
      rw [show μ ((1, (.some p, y)), (1 : I)) = 0 from Subtype.ext (by simp [μ]), circleQuot_zero]
      exact (l.toFun _).2
  · have hl : ∀ s, (l.toFun (.some q, y)).1 s = X.act W g ((l.toFun (.some p, y)).1 s) := fun s =>
      congrArg (fun ω => (ω : X.loop.space W).1 s) (l.map_act g hg p q y hq)
    exact Subtype.ext (Prod.ext (ContinuousMap.ext fun s =>
      (congrArg (f.toHom.map W) (hl _)).trans (f.map_act W g _)) (hl _))

variable (𝒰) in
/-- The prespectrum all of whose spaces are a point. -/
def pointPrespectrum : GPrespectrum.{w, u, v} 𝒰 where
  space _ := PUnit
  base _ := PUnit.unit
  structureMap _ _ _ := .const _ PUnit.unit
  structureMap_base _ _ _ _ := rfl
  structureMap_infty _ _ _ _ := rfl
  structureMap_self _ _ := rfl
  structureMap_trans _ _ _ _ _ _ _ _ := rfl
  act _ _ x := x
  continuous_act _ := continuous_snd
  act_one _ _ := rfl
  act_mul _ _ _ _ := rfl
  act_base _ _ := rfl
  structureMap_act _ _ _ _ _ _ _ _ := rfl

variable (Y) in
/-- The map from the point prespectrum. -/
def fromPoint : pointPrespectrum 𝒰 ⟶ Y where
  toHom :=
    { map := fun W => .const _ (Y.base W)
      map_base := fun _ => rfl
      map_structureMap := fun V W h p => (Y.structureMap_base V W h p.2).symm }
  map_act W g _ := (Y.act_base W g).symm

/-- A path in the fibre of `* ⟶ Y` is a loop: a map `F(* ⟶ Y) ⟶ ΩY` inverse to `i`. -/
theorem homotopyFiber.exists_retraction :
    ∃ r : homotopyFiber (fromPoint Y) ⟶ Y.loop,
      homotopyFiber.incl (fromPoint Y) (loopEval Y) ≫ r = 𝟙 _ := by
  have hq : ∀ W, IsQuotientMap ((ContinuousMap.id
      ((homotopyFiber (fromPoint Y)).space W)).prodMap circleQuot) := fun W =>
    (isProperMap_id.prodMap circleQuot.continuous.isProperMap).isClosedMap.isQuotientMap
      ((ContinuousMap.id _).prodMap circleQuot).continuous
      (Function.surjective_id.prodMap circleQuot_surjective)
  let e : ∀ W, C((homotopyFiber (fromPoint Y)).space W × I, Y.space W) := fun W =>
    ⟨fun z => z.1.1.1 z.2, ((continuous_subtype_val.comp continuous_fst).fst).eval continuous_snd⟩
  have he : ∀ W, Function.FactorsThrough (e W) ((ContinuousMap.id _).prodMap circleQuot) := by
    rintro W ⟨p, s⟩ ⟨p', t⟩ h
    obtain ⟨rfl, hst⟩ := Prod.ext_iff.1 h
    rcases circleQuot_fibre hst with rfl | hs
    · rfl
    · have hb : ∀ s, circleQuot s = ∞ → p.1.1 s = Y.base W := fun s hs => by
        rcases (circleQuot_eq_infty_iff s).1 hs with h0 | h1
        · rw [show s = 0 from Subtype.ext h0]; exact p.2.1
        · rw [show s = 1 from Subtype.ext h1]; exact p.2.2
      exact (hb s hs).trans (hb t (hst.symm.trans hs)).symm
  let l : ∀ W, C((homotopyFiber (fromPoint Y)).space W × OnePoint ℝ, Y.space W) := fun W =>
    (hq W).lift (e W) (he W)
  have hl : ∀ W p t, l W (p, circleQuot t) = p.1.1 t := fun W p t =>
    DFunLike.congr_fun ((hq W).lift_comp (e W) (he W)) (p, t)
  have hi : ∀ W p, l W (p, ∞) = Y.base W := fun W p => by
    rw [← circleQuot_zero, hl]
    exact p.2.1
  let m : ∀ W, C((homotopyFiber (fromPoint Y)).space W, Y.loop.space W) := fun W =>
    ⟨fun p => ⟨(l W).curry p, hi W p⟩, (l W).curry.continuous.subtype_mk _⟩
  have lext : ∀ W (a b : Y.loop.space W),
      (∀ t, a.1 (circleQuot t) = b.1 (circleQuot t)) → a = b := fun W a b h =>
    Subtype.ext (ContinuousMap.ext fun z => by
      obtain ⟨t, rfl⟩ := circleQuot_surjective z
      exact h t)
  let rh : (homotopyFiber (fromPoint Y)).toPrespectrum ⟶ Y.loop.toPrespectrum :=
    { map := m
      map_base := fun W => lext W _ _ fun t => (hl W _ t).trans rfl
      map_structureMap := fun V W h p => lext W _ _ fun t =>
        (hl W _ t).trans (congrArg (fun z => Y.structureMap V W h (z, p.2)) (hl V p.1 t)).symm }
  refine ⟨⟨rh, fun W g p => lext W _ _ fun t =>
    (hl W _ t).trans (congrArg (Y.act W g) (hl W p t)).symm⟩, ?_⟩
  refine GPrespectrum.Hom.ext (Prespectrum.Hom.ext (funext fun W => ContinuousMap.ext fun ω => ?_))
  exact lext W _ _ fun t => hl W _ t

/-- `∂` is injective when the source of the morphism is a point: `F(* ⟶ Y)` is `ΩY`. -/
theorem homotopyFiber.connecting_fromPoint_injective :
    Function.Injective (homotopyFiber.connecting H T n (fromPoint Y)) := by
  obtain ⟨r, hr⟩ := homotopyFiber.exists_retraction (Y := Y)
  intro x y h
  obtain ⟨a, rfl⟩ := (loopMap_bijective Y H T n).surjective x
  obtain ⟨b, rfl⟩ := (loopMap_bijective Y H T n).surjective y
  rw [homotopyFiber.connecting_loopMap, homotopyFiber.connecting_loopMap] at h
  have := congrArg (StableClasses.map r) h
  rw [← StableClasses.map_comp, ← StableClasses.map_comp, hr, StableClasses.map_id,
    StableClasses.map_id] at this
  rw [this]

/-- `∂ : π_{k+1}(Y) → π_k(F(* ⟶ Y))` is bijective: there `F(* ⟶ Y)` is `ΩY` and `∂` is the
inverse of the loop isomorphism. -/
theorem homotopyFiber.connecting_fromPoint_bijective :
    Function.Bijective (homotopyFiber.connecting H T n (fromPoint Y)) := by
  refine ⟨homotopyFiber.connecting_fromPoint_injective, fun z => ?_⟩
  induction z using Quot.ind with | mk g => ?_
  obtain ⟨W, g⟩ := g
  obtain ⟨r, hr⟩ := homotopyFiber.exists_retraction (Y := Y)
  refine ⟨loopMap Y H T n (g.map r).cls, ?_⟩
  rw [homotopyFiber.connecting_loopMap]
  refine congrArg StableRep.cls (StableRep.ext (ContinuousMap.ext fun z => ?_))
  set v := g.toFun z
  obtain ⟨ω, hω⟩ : ∃ ω : Y.loop.space W,
      (homotopyFiber.incl (fromPoint Y) (loopEval Y)).toHom.map W ω = v := by
    have hq : IsQuotientMap circleQuot :=
      circleQuot.continuous.isClosedMap.isQuotientMap circleQuot.continuous circleQuot_surjective
    have hv : Function.FactorsThrough v.1.1 circleQuot := fun s t h => by
      rcases circleQuot_fibre h with rfl | hs
      · rfl
      · have hb : ∀ s, circleQuot s = ∞ → v.1.1 s = Y.base W := fun s hs => by
          rcases (circleQuot_eq_infty_iff s).1 hs with h0 | h1
          · rw [show s = 0 from Subtype.ext h0]; exact v.2.1
          · rw [show s = 1 from Subtype.ext h1]; exact v.2.2
        exact (hb s hs).trans (hb t (h.symm.trans hs)).symm
    refine ⟨⟨hq.lift v.1.1 hv, ?_⟩, Subtype.ext (Prod.ext (ContinuousMap.ext fun t => ?_) rfl)⟩
    · rw [← circleQuot_zero]
      exact (DFunLike.congr_fun (hq.lift_comp v.1.1 hv) (0 : I)).trans v.2.1
    · exact DFunLike.congr_fun (hq.lift_comp v.1.1 hv) t
  show (homotopyFiber.incl (fromPoint Y) (loopEval Y)).toHom.map W (r.toHom.map W v) = v
  have := congrArg (fun φ : Y.loop ⟶ Y.loop => φ.toHom.map W ω) hr
  rw [← hω, show r.toHom.map W ((homotopyFiber.incl (fromPoint Y) (loopEval Y)).toHom.map W ω) = ω
    from this]

/-- The projection `F(f) ⟶ X`. -/
def homotopyFiber.proj (f : X ⟶ Y) : homotopyFiber f ⟶ X where
  toHom :=
    { map := fun _ => ⟨fun p => p.1.2, continuous_subtype_val.snd⟩
      map_base := fun _ => rfl
      map_structureMap := fun _ _ _ _ => rfl }
  map_act _ _ _ := rfl

/-- The map `F(f) ⟶ F(f')` of a commutative square. -/
def homotopyFiber.mapSquare {X' Y' : GPrespectrum.{w, u, v} 𝒰} {f : X ⟶ Y} {f' : X' ⟶ Y'}
    (a : X ⟶ X') (b : Y ⟶ Y') (h : f ≫ b = a ≫ f') : homotopyFiber f ⟶ homotopyFiber f' where
  toHom :=
    { map := fun W => ⟨fun p => ⟨((b.toHom.map W).comp p.1.1, a.toHom.map W p.1.2),
          (congrArg (b.toHom.map W) p.2.1).trans (b.toHom.map_base W),
          (congrArg (b.toHom.map W) p.2.2).trans
            (congrArg (fun φ : X ⟶ Y' => φ.toHom.map W p.1.2) h)⟩,
        (((ContinuousMap.continuous_postcomp _).comp continuous_subtype_val.fst).prodMk
          ((a.toHom.map W).continuous.comp continuous_subtype_val.snd)).subtype_mk _⟩
      map_base := fun W => Subtype.ext (Prod.ext
        (ContinuousMap.ext fun _ => b.toHom.map_base W) (a.toHom.map_base W))
      map_structureMap := fun V W h _ => Subtype.ext (Prod.ext
        (ContinuousMap.ext fun _ => b.toHom.map_structureMap V W h _)
        (a.toHom.map_structureMap V W h _)) }
  map_act W g _ := Subtype.ext (Prod.ext
    (ContinuousMap.ext fun _ => b.map_act W g _) (a.map_act W g _))

/-- **`∂` is natural** in the morphism `f`. -/
theorem homotopyFiber.connecting_natural {X' Y' : GPrespectrum.{w, u, v} 𝒰} {f : X ⟶ Y}
    {f' : X' ⟶ Y'} (a : X ⟶ X') (b : Y ⟶ Y') (h : f ≫ b = a ≫ f')
    (y : Y.homotopyGroup H T (n + 1)) :
    StableClasses.map (homotopyFiber.mapSquare a b h) (homotopyFiber.connecting H T n f y) =
      homotopyFiber.connecting H T n f' (StableClasses.map b y) := by
  obtain ⟨c, rfl⟩ := (loopMap_bijective Y H T n).surjective y
  rw [loopMap_map, homotopyFiber.connecting_loopMap, homotopyFiber.connecting_loopMap]
  induction c using Quot.ind with | mk l => ?_
  refine congrArg StableRep.cls (StableRep.ext (ContinuousMap.ext fun z => ?_))
  exact Subtype.ext (Prod.ext rfl (a.toHom.map_base _))

/-- **Exactness at `π_k(F(f))`**: the image of `∂` is the kernel of the projection to `π_k(X)`. -/
theorem homotopyFiber.exists_connecting_eq_iff (f : X ⟶ Y)
    (z : (homotopyFiber f).homotopyGroup H T n) :
    (∃ y, homotopyFiber.connecting H T n f y = z) ↔
      StableClasses.map (homotopyFiber.proj f) z =
        (StableRep.const X H T _ (fun _ y => y) T le_rfl).cls := by
  constructor
  · rintro ⟨y, rfl⟩
    obtain ⟨W, g, hg, h⟩ := homotopyFiber.connecting_over_base f y
    rw [hg]
    refine Eq.trans ?_ (StableRep.const_cls_eq le_rfl g.le).symm
    exact congrArg StableRep.cls (StableRep.ext (ContinuousMap.ext fun x => h x))
  · intro hz
    induction z using Quot.ind with | mk g => ?_
    obtain ⟨V, g⟩ := g
    obtain ⟨W, hVW, hW⟩ :=
      (StableClasses.cls_eq_const_iff (g.map (homotopyFiber.proj f)) le_rfl).1 hz
    rw [← StableRep.map_stab] at hW
    show ∃ y, homotopyFiber.connecting H T n f y = g.cls
    rw [← g.cls_stab hVW]
    generalize g.stab hVW = g at hW
    obtain ⟨K, h0, h1, hi, hb, ha⟩ := hW
    have hK : ∀ x, K (1, x) = X.base W := fun ⟨p, y⟩ => by
      induction p using OnePoint.rec with
      | infty => exact hi 1 y
      | coe p => exact h1 p y
    let Z := OnePoint ↥(W.1 ⊓ T.1ᗮ) × (Fin n → OnePoint ℝ)
    let P : C(Z × ℝ, Y.space W) :=
      ⟨fun q => if q.2 ≤ 1 then (g.toFun q.1).1.1 (Set.projIcc 0 1 zero_le_one q.2)
          else f.toHom.map W (K (Set.projIcc 0 1 zero_le_one (q.2 - 1), q.1)), by
        refine Continuous.if_le ?_ ?_ continuous_snd continuous_const fun q hq => ?_
        · exact (continuous_subtype_val.comp (g.toFun.continuous.comp continuous_fst)).fst.eval
            (continuous_projIcc.comp continuous_snd)
        · exact (f.toHom.map W).continuous.comp (K.continuous.comp ((continuous_projIcc.comp
            (continuous_snd.sub continuous_const)).prodMk continuous_fst))
        · rw [hq, sub_self, Set.projIcc_right, Set.projIcc_left]
          exact (g.toFun q.1).2.2.trans (congrArg (f.toHom.map W) (h0 q.1).symm)⟩
    have hP : ∀ x (s : I), P (x, s) = (g.toFun x).1.1 s := fun x s => by
      refine (if_pos s.2.2).trans ?_
      rw [Set.projIcc_val]
    have hP' : ∀ x (t : I), P (x, 1 + t) = f.toHom.map W (K (t, x)) := fun x t => by
      rcases eq_or_lt_of_le t.2.1 with h | h
      · obtain rfl : 0 = t := Subtype.ext h
        rw [h0, show (1 : ℝ) + (0 : I) = (1 : I) by simp, hP]
        exact (g.toFun x).2.2
      · refine (if_neg (not_le.2 (lt_add_of_pos_right 1 h))).trans ?_
        rw [add_sub_cancel_left, Set.projIcc_val]
    have hPb : ∀ x, g.toFun x = (homotopyFiber f).base W → (∀ t, K (t, x) = X.base W) →
        ∀ u, P (x, u) = Y.base W := fun x hg hk u => by
      by_cases hu : u ≤ 1
      · refine (if_pos hu).trans ?_
        rw [hg]
        rfl
      · refine (if_neg hu).trans ?_
        rw [hk, f.toHom.map_base]
    have hPa : ∀ k ∈ H, ∀ (p q : ↥(W.1 ⊓ T.1ᗮ)) (y : Fin n → OnePoint ℝ), (q : U) = 𝒰.act k p →
        ∀ u, P ((.some q, y), u) = Y.act W k (P ((.some p, y), u)) := fun k hk p q y hq u => by
      by_cases hu : u ≤ 1
      · refine (if_pos hu).trans ((congrArg (fun w : (homotopyFiber f).space W =>
          w.1.1 (Set.projIcc 0 1 zero_le_one u)) (g.map_act k hk p q y hq)).trans ?_)
        exact congrArg (Y.act W k) (if_pos hu).symm
      · refine (if_neg hu).trans ((congrArg (f.toHom.map W) (ha _ k hk p q y hq)).trans ?_)
        exact (f.map_act W k _).trans (congrArg (Y.act W k) (if_neg hu).symm)
    let ψ : C((I × Z) × I, Y.space W) :=
      P.comp ⟨fun q => (q.1.2, (q.2 : ℝ) * (1 + q.1.1)), by fun_prop⟩
    have hψ : ∀ x, ψ (x, 0) = Y.base W := fun x => by
      show P (x.2, ((0 : I) : ℝ) * (1 + x.1)) = _
      rw [Set.Icc.coe_zero, zero_mul, ← Set.Icc.coe_zero, hP]
      exact (g.toFun x.2).2.1
    have hψ' : ∀ x, ψ (x, 1) = f.toHom.map W (K x) := fun x => by
      show P (x.2, ((1 : I) : ℝ) * (1 + x.1)) = _
      rw [Set.Icc.coe_one, one_mul, hP']
    let E : C(I × Z, (homotopyFiber f).space W) :=
      ⟨fun x => ⟨(ψ.curry x, K x), hψ x, hψ' x⟩,
        (ψ.curry.continuous.prodMk K.continuous).subtype_mk _⟩
    let g' : (homotopyFiber (fromPoint Y)).SRep H T n W :=
      { le := g.le
        toFun := ⟨fun x => ⟨(ψ.curry (1, x), PUnit.unit), hψ (1, x), (hψ' (1, x)).trans
            ((congrArg (f.toHom.map W) (hK x)).trans (f.toHom.map_base W))⟩,
          ((ψ.curry.continuous.comp (continuous_const.prodMk continuous_id)).prodMk
            continuous_const).subtype_mk _⟩
        map_infty := fun y => Subtype.ext (Prod.ext (ContinuousMap.ext fun s =>
          hPb _ (g.map_infty y) (fun t => hi t y) _) rfl)
        map_base := fun p y hy => Subtype.ext (Prod.ext (ContinuousMap.ext fun s =>
          hPb _ (g.map_base p y hy) (fun t => hb t p y hy) _) rfl)
        map_act := fun k hk p q y hq => Subtype.ext (Prod.ext (ContinuousMap.ext fun s =>
          hPa k hk p q y hq _) rfl) }
    have hm : fromPoint Y ≫ 𝟙 Y = fromPoint X ≫ f := GPrespectrum.Hom.ext (Prespectrum.Hom.ext
      (funext fun W => ContinuousMap.ext fun _ => (f.toHom.map_base W).symm))
    have hE : g.Homot (g'.map (homotopyFiber.mapSquare (fromPoint X) (𝟙 Y) hm)) := by
      refine ⟨E, fun x => ?_, fun p y => ?_, fun t y => ?_, fun t p y hy => ?_,
        fun t k hk p q y hq => ?_⟩
      · refine Subtype.ext (Prod.ext (ContinuousMap.ext fun s => ?_) (h0 x))
        show P (x, (s : ℝ) * (1 + (0 : I))) = _
        rw [Set.Icc.coe_zero, add_zero, mul_one, hP]
      · exact Subtype.ext (Prod.ext rfl (hK _))
      · exact Subtype.ext (Prod.ext (ContinuousMap.ext fun s =>
          hPb _ (g.map_infty y) (fun t => hi t y) _) (hi t y))
      · exact Subtype.ext (Prod.ext (ContinuousMap.ext fun s =>
          hPb _ (g.map_base p y hy) (fun t => hb t p y hy) _) (hb t p y hy))
      · exact Subtype.ext (Prod.ext (ContinuousMap.ext fun s =>
          hPa k hk p q y hq _) (ha t k hk p q y hq))
    obtain ⟨y, hy⟩ := homotopyFiber.connecting_fromPoint_bijective.surjective g'.cls
    refine ⟨y, ?_⟩
    have h := homotopyFiber.connecting_natural (fromPoint X) (𝟙 Y) hm y
    rw [StableClasses.map_id, hy] at h
    exact h.symm.trans hE.cls_eq.symm

/-- **Exactness at `π_{k+1}(Y)`**: the kernel of `∂` is the image of `π_{k+1}(X)`. -/
theorem homotopyFiber.exists_map_eq_iff (f : X ⟶ Y) (y : Y.homotopyGroup H T (n + 1)) :
    (∃ x, StableClasses.map f x = y) ↔ homotopyFiber.connecting H T n f y =
      (StableRep.const (homotopyFiber f) H T _ (fun _ y => y) T le_rfl).cls := by
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨W, h, e⟩ := homotopyFiber.connecting_map f x
    exact e.trans (StableRep.const_cls_eq le_rfl h).symm
  · intro hy
    obtain ⟨c, rfl⟩ := (loopMap_bijective Y H T n).surjective y
    rw [homotopyFiber.connecting_loopMap] at hy
    induction c using Quot.ind with | mk l => ?_
    obtain ⟨V, l⟩ := l
    obtain ⟨W, hVW, hW⟩ := (StableClasses.cls_eq_const_iff
      (l.map (homotopyFiber.incl f (loopEval Y))) le_rfl).1 hy
    rw [← StableRep.map_stab] at hW
    show ∃ x, StableClasses.map f x = loopMap Y H T n l.cls
    rw [← l.cls_stab hVW]
    generalize l.stab hVW = l at hW
    obtain ⟨K, h0, h1, hi, hb, ha⟩ := hW
    have hK : ∀ x, K (1, x) = (homotopyFiber f).base W := fun ⟨p, y⟩ => by
      induction p using OnePoint.rec with
      | infty => exact hi 1 y
      | coe p => exact h1 p y
    let Z := OnePoint ↥(W.1 ⊓ T.1ᗮ) × (Fin n → OnePoint ℝ)
    -- the loops in `X`
    let k : (homotopyFiber (fromPoint X)).SRep H T n W :=
      { le := l.le
        toFun := ⟨fun x => ⟨((⟨fun q => (K (σ q.2, q.1)).1.2, by fun_prop⟩ :
              C(Z × I, X.space W)).curry x, PUnit.unit), by
            show (K (σ 0, x)).1.2 = _
            rw [unitInterval.symm_zero, hK]
            rfl, by
            show (K (σ 1, x)).1.2 = _
            rw [unitInterval.symm_one, h0]
            rfl⟩, by fun_prop⟩
        map_infty := fun y => Subtype.ext (Prod.ext (ContinuousMap.ext fun s =>
          congrArg (fun w : (homotopyFiber f).space W => w.1.2) (hi _ y)) rfl)
        map_base := fun p y hy => Subtype.ext (Prod.ext (ContinuousMap.ext fun s =>
          congrArg (fun w : (homotopyFiber f).space W => w.1.2) (hb _ p y hy)) rfl)
        map_act := fun k hk p q y hq => Subtype.ext (Prod.ext (ContinuousMap.ext fun s =>
          congrArg (fun w : (homotopyFiber f).space W => w.1.2) (ha _ k hk p q y hq)) rfl) }
    let α : C(I, I) := ⟨fun τ => Set.projIcc 0 1 zero_le_one (2 * τ : ℝ),
      continuous_projIcc.comp (by fun_prop)⟩
    let β : C(I, I) := ⟨fun τ => Set.projIcc 0 1 zero_le_one (2 * τ - 1 : ℝ),
      continuous_projIcc.comp (by fun_prop)⟩
    let M : C((I × Z) × I, Y.space W) :=
      ⟨fun q => (K (σ q.2 * α q.1.1, q.1.2)).1.1 (σ (σ q.2 * σ (β q.1.1))),
        (continuous_subtype_val.comp (K.continuous.comp (by fun_prop))).fst.eval (by fun_prop)⟩
    have hM : ∀ x, M (x, 0) = Y.base W := fun ⟨τ, x⟩ => by
      show (K (σ 0 * α τ, x)).1.1 (σ (σ 0 * σ (β τ))) = _
      rw [unitInterval.symm_zero, one_mul, one_mul, unitInterval.symm_symm]
      rcases le_total (2 * τ : ℝ) 1 with h | h
      · rw [show β τ = 0 from Set.projIcc_of_le_left zero_le_one (sub_nonpos.2 h)]
        exact (K (α τ, x)).2.1
      · rw [show α τ = 1 from Set.projIcc_of_right_le zero_le_one h, hK]
        rfl
    have hM' : ∀ x, M (x, 1) = Y.base W := fun ⟨τ, x⟩ => by
      show (K (σ 1 * α τ, x)).1.1 (σ (σ 1 * σ (β τ))) = _
      rw [unitInterval.symm_one, zero_mul, zero_mul, unitInterval.symm_zero]
      refine (K (0, x)).2.2.trans ?_
      rw [h0]
      exact f.toHom.map_base W
    let E : C(I × Z, (homotopyFiber (fromPoint Y)).space W) :=
      ⟨fun x => ⟨(M.curry x, PUnit.unit), hM x, hM' x⟩,
        (M.curry.continuous.prodMk continuous_const).subtype_mk _⟩
    have hm : fromPoint X ≫ f = 𝟙 _ ≫ fromPoint Y := GPrespectrum.Hom.ext (Prespectrum.Hom.ext
      (funext fun W => ContinuousMap.ext fun _ => f.toHom.map_base W))
    have hE : (l.map (homotopyFiber.incl (fromPoint Y) (loopEval Y))).Homot
        (k.map (homotopyFiber.mapSquare (𝟙 _) f hm)) := by
      refine ⟨E, fun x => ?_, fun p y => ?_, fun t y => ?_, fun t p y hy => ?_,
        fun t k hk p q y hq => ?_⟩
      · refine Subtype.ext (Prod.ext (ContinuousMap.ext fun s => ?_) rfl)
        show (K (σ s * α 0, x)).1.1 (σ (σ s * σ (β 0))) = _
        rw [show α 0 = 0 from Set.projIcc_of_le_left zero_le_one (by simp),
          show β 0 = 0 from Set.projIcc_of_le_left zero_le_one (by simp), mul_zero,
          unitInterval.symm_zero, mul_one, unitInterval.symm_symm, h0]
        rfl
      · refine Subtype.ext (Prod.ext (ContinuousMap.ext fun s => ?_) rfl)
        show (K (σ s * α 1, _)).1.1 (σ (σ s * σ (β 1))) = _
        rw [show α 1 = 1 from Set.projIcc_of_right_le zero_le_one (by norm_num),
          show β 1 = 1 from Set.projIcc_of_right_le zero_le_one (by norm_num), mul_one,
          unitInterval.symm_one, mul_zero, unitInterval.symm_zero]
        exact (K (σ s, _)).2.2
      · exact Subtype.ext (Prod.ext (ContinuousMap.ext fun s =>
          congrArg (fun w : (homotopyFiber f).space W => w.1.1 _) (hi _ y)) rfl)
      · exact Subtype.ext (Prod.ext (ContinuousMap.ext fun s =>
          congrArg (fun w : (homotopyFiber f).space W => w.1.1 _) (hb _ p y hy)) rfl)
      · exact Subtype.ext (Prod.ext (ContinuousMap.ext fun s =>
          congrArg (fun w : (homotopyFiber f).space W => w.1.1 _) (ha _ k hk p q y hq)) rfl)
    obtain ⟨x, hx⟩ := homotopyFiber.connecting_fromPoint_bijective.surjective k.cls
    refine ⟨x, homotopyFiber.connecting_fromPoint_injective ?_⟩
    rw [← homotopyFiber.connecting_natural (𝟙 _) f hm, hx, homotopyFiber.connecting_loopMap]
    exact hE.cls_eq.symm

end CoordinateFree.GPrespectrum

namespace HT.Witnesses.AlgebraicTopology.Spectrum.Equivariant.CofiberSequence

open CoordinateFree CoordinateFree.GPrespectrum
open HT.Witnesses.AlgebraicTopology.Spectrum.Equivariant.HomotopyGroups

/-- `∂` does not reverse the loop coordinate and is not zero: on a fixed plane of the sphere
prespectrum, for `* ⟶ S`, the class of `g` and that of `g` with the last coordinate reversed have
different images, the first being `i_*` of the class of the loops of `g`. -/
theorem exists_connecting_cls_ne :
    ∃ (U : Type) (_ : NormedAddCommGroup U) (_ : InnerProductSpace ℝ U) (𝒰 : GUniverse ℤˣ U)
      (X Y : GPrespectrum.{0, 0, 0} 𝒰) (f : X ⟶ Y) (T : 𝒰.indexingSet)
      (l : Y.loop.SRep ⊤ T 1 T) (g g₁ : Y.SRep ⊤ T 2 T),
      (∀ p y, g₁.toFun (p, y) =
        g.toFun (p, Function.update y 1 (OnePoint.map Neg.neg (y 1)))) ∧
      (∀ p y s, g.toFun (p, Fin.snoc y s) = (loopEval Y).map T (l.toFun (p, y), s)) ∧
      homotopyFiber.connecting ⊤ T 1 f g.cls =
        StableClasses.map (homotopyFiber.incl f (loopEval Y)) l.cls ∧
      homotopyFiber.connecting ⊤ T 1 f g₁.cls ≠
        StableClasses.map (homotopyFiber.incl f (loopEval Y)) l.cls := by
  obtain ⟨T, l, g, g₁, g₂, hadj, h₁, -, n₁, -, hα⟩ :=
    exists_adjoint_frames (𝒰 := signRealUniverse)
  have hd : homotopyFiber.connecting ⊤ T 1 (fromPoint (sphereGPrespectrum signRealUniverse))
      g.cls = StableClasses.map (homotopyFiber.incl (fromPoint _) (loopEval _)) l.cls := by
    rw [← hα, homotopyFiber.connecting_loopMap]
  exact ⟨WithLp 2 (↥realInfty × ↥realInfty), _, _, signRealUniverse, pointPrespectrum _,
    sphereGPrespectrum signRealUniverse, fromPoint _, T, l, g, g₁, h₁, hadj, hd, fun e =>
      n₁ (homotopyFiber.connecting_fromPoint_injective (hd.trans e.symm))⟩

/-- `i` does not reverse paths: some loop at some time has its value at `q t`, which is not its
value at `q (1 - t)`. -/
theorem exists_incl_path_ne :
    ∃ (U : Type) (_ : NormedAddCommGroup U) (_ : InnerProductSpace ℝ U) (𝒰 : GUniverse ℤˣ U)
      (X Y : GPrespectrum.{0, 0, 0} 𝒰) (f : X ⟶ Y) (W : 𝒰.indexingSet) (ω : Y.loop.space W)
      (t : I), ((homotopyFiber.incl f (loopEval Y)).toHom.map W ω).1.1 t =
          (loopEval Y).map W (ω, circleQuot t) ∧
        (loopEval Y).map W (ω, circleQuot t) ≠
          (loopEval Y).map W (ω, circleQuot (unitInterval.symm t)) := by
  obtain ⟨u, hu0, hu⟩ := signRealUniverse.exists_fixed
  let W := lineIndex signRealUniverse u fun g => ⟨1, by rw [hu, one_smul]⟩
  let ω : ContinuousMap.BasedMap (∞ : OnePoint ℝ) (signSphere.base W) :=
    ⟨⟨fun s => lineSphere hu0 s, (lineSphere hu0).continuous⟩, rfl⟩
  let t : I := ⟨1 / 4, by norm_num⟩
  refine ⟨WithLp 2 (↥realInfty × ↥realInfty), _, _, signRealUniverse, pointPrespectrum _,
    sphereGPrespectrum signRealUniverse, fromPoint _, W, ω, t, rfl, fun h => ?_⟩
  rcases circleQuot_fibre ((lineSphere hu0).injective h) with e | e
  · have := congrArg Subtype.val e
    simp only [t, unitInterval.coe_symm_eq] at this
    norm_num at this
  · rcases (circleQuot_eq_infty_iff t).1 e with e | e <;> norm_num [t] at e

end HT.Witnesses.AlgebraicTopology.Spectrum.Equivariant.CofiberSequence

end
