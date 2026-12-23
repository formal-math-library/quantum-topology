import Canon.Lemmas.BandInsulator.KHom
import Canon.Lemmas.BandInsulator.SymmorphicExt

/-!
# Twisted bundles of a symmorphic lattice symmetry

Twisted bundles on the torus for a symmorphic lattice symmetry are the same as those for its point
group, a translation acting by its phase.

## Main definitions

* `AltlandZirnbauer.LatticeSymmetry.Symmorphic.toPoint`,
  `AltlandZirnbauer.LatticeSymmetry.Symmorphic.ofPoint`: the two transfers.

## Main results

* `AltlandZirnbauer.LatticeSymmetry.Symmorphic.existsUnique_moduleClasses_addEquiv`,
  `AltlandZirnbauer.LatticeSymmetry.Symmorphic.exists_karoubiK_addEquiv`: the isomorphisms of the
  K-groups that restrict a bundle along the section.
-/

noncomputable section

open KTheory Bundle

namespace AltlandZirnbauer

/-- Conjugation of the circle by a sign. -/
lemma signConj_coe_circle (r : ℤˣ) (z : Circle) : signConj r (z : ℂ) = (signAct r z : Circle) := by
  rcases Int.units_eq_one_or r with rfl | rfl
  · simp [signConj, signAct]
  · simp [signConj, signAct, ← Circle.coe_inv_eq_conj]

/-- Equal elements act equally. -/
lemma op_eq_of_eq {τ : EquivariantTwist} (E : TwistedBundle τ) {e e' : τ.extension.carrier}
    (he : e = e') {x y : τ.space} (h : y = τ.liftAct e x) (h' : y = τ.liftAct e' x)
    (v : E.bundle.E x) : E.op e h v = E.op e' h' v := by
  subst he
  rfl

/-- The point of the total space reached by an element does not depend on the name of the target. -/
lemma op_mk_eq {τ : EquivariantTwist} (E : TwistedBundle τ) (e : τ.extension.carrier)
    {x y : τ.space} (h : y = τ.liftAct e x) (v : E.bundle.E x) :
    (⟨y, E.op e h v⟩ : TotalSpace ℂ E.bundle.E) = ⟨τ.liftAct e x, E.op e rfl v⟩ := by
  subst h
  rfl

/-- A sum map is homogeneous. -/
lemma sum_map_smul {τ : EquivariantTwist} {P Q R : TwistedBundle τ} {y : τ.space}
    (f : P.bundle.E y ≃ₗ[ℂ] Q.bundle.E y × R.bundle.E y) (c : ℂ) (w : P.bundle.E y) :
    f (c • w) = (c • (f w).1, c • (f w).2) :=
  map_smul f c w

/-- Multiplication by a continuous function is continuous on a bundle over a compact base. -/
lemma continuous_smul_fibre {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (ξ : ComplexVectorBundle X) {c : X → ℂ} (hc : Continuous c) :
    Continuous fun p : TotalSpace ℂ ξ.E => (⟨p.proj, c p.proj • p.snd⟩ : TotalSpace ℂ ξ.E) := by
  obtain ⟨k, ⟨j⟩⟩ := FreeFermion.exists_embedding ξ
  refine j.isInducing.continuous_iff.2 (ξ.continuous_proj.prodMk
    (((hc.comp ξ.continuous_proj).smul j.continuous).congr fun p => ?_))
  show c p.proj • j.map p.proj p.snd = j.map p.proj (c p.proj • p.snd)
  rw [map_smul]

namespace LatticeSymmetry.Symmorphic

variable {d : ℕ} {σ : LatticeSymmetry d} (s : σ.Symmorphic)

/-- The action on the torus of the image of an element. -/
lemma act_map (e : σ.extension.carrier) (x : σ.Torus) :
    σ.momentumAct (s.sec (s.extension.ext.rightHom (s.map e))) x =
      σ.momentumAct (σ.extension.ext.rightHom e) x := by
  rw [s.rightHom_map, s.momentumAct_sec]

/-- The action on the torus of a lift over the section. -/
lemma act_sectionLift (e : s.extension.carrier) (x : σ.Torus) :
    σ.momentumAct (σ.extension.ext.rightHom (s.sectionLift e)) x =
      σ.momentumAct (s.sec (s.extension.ext.rightHom e)) x := by
  rw [s.rightHom_sectionLift]

/-- The map of a point-group element on a bundle for the lattice symmetry. -/
def toPointOp (E : TwistedBundle σ.twist) (e : s.extension.carrier) {x y : σ.twist.space}
    (h : y = σ.momentumAct (s.sec (s.extension.ext.rightHom e)) x) :
    E.bundle.E x →ₛₗ[signConj (s.antiunitary (s.extension.ext.rightHom e))] E.bundle.E y where
  toFun v := E.op (s.sectionLift e) (h.trans (s.act_sectionLift e x).symm) v
  map_add' := map_add _
  map_smul' r v := by
    rw [LinearMap.map_smulₛₗ]
    congr 2
    exact congrArg signConj ((congrArg σ.antiunitary (s.rightHom_sectionLift e)).trans
      ((s.antiunitary_proj _).trans (congrArg s.antiunitary (s.proj_sec _))))

/-- The maps of point-group elements multiply. -/
lemma toPointOp_mul (E : TwistedBundle σ.twist) (e e' : s.extension.carrier)
    {x y z : σ.twist.space} (h : y = σ.momentumAct (s.sec (s.extension.ext.rightHom e')) x)
    (h' : z = σ.momentumAct (s.sec (s.extension.ext.rightHom e)) y)
    (h'' : z = σ.momentumAct (s.sec (s.extension.ext.rightHom (e * e'))) x) (v : E.bundle.E x) :
    s.toPointOp E (e * e') h'' v = s.toPointOp E e h' (s.toPointOp E e' h v) := by
  have hm : s.sectionLift (e * e') = s.sectionLift e * s.sectionLift e' := map_mul _ _ _
  show E.op (s.sectionLift (e * e')) _ v = E.op _ _ (E.op _ _ v)
  rw [op_eq_of_eq E hm _ (hm ▸ h''.trans (s.act_sectionLift (e * e') x).symm)]
  exact E.op_mul _ _ _ _ _ v

/-- The circle acts by scalars. -/
lemma toPointOp_inl (E : TwistedBundle σ.twist) (z : Circle) {x : σ.twist.space}
    (h : x = σ.momentumAct (s.sec (s.extension.ext.rightHom (s.extension.ext.inl z))) x)
    (v : E.bundle.E x) : s.toPointOp E (s.extension.ext.inl z) h v = (z : ℂ) • v :=
  (op_eq_of_eq E (s.sectionLift_inl z) _ (σ.twist.liftAct_inl z x).symm v).trans
    (E.op_inl z _ v)

/-- The unit acts as the identity. -/
lemma toPointOp_one (E : TwistedBundle σ.twist) {x : σ.twist.space}
    (h : x = σ.momentumAct (s.sec (s.extension.ext.rightHom 1)) x) (v : E.bundle.E x) :
    s.toPointOp E 1 h v = ((1 : Circle) : ℂ) • v := by
  show E.op (s.sectionLift 1) _ v = _
  have h1 : x = σ.twist.liftAct 1 x := by
    show x = σ.twist.act (σ.twist.extension.ext.rightHom 1) x
    rw [map_one, σ.twist.act_one]
  rw [op_eq_of_eq E (map_one s.sectionLift) _ h1, Circle.coe_one, one_smul]
  exact KTheory.op_one E h1 v

/-- A point-group element acts continuously. -/
lemma continuous_toPointOp (E : TwistedBundle σ.twist) (e : s.extension.carrier) :
    Continuous fun p : TotalSpace ℂ E.bundle.E =>
      (⟨σ.momentumAct (s.sec (s.extension.ext.rightHom e)) p.proj,
        s.toPointOp E e rfl p.snd⟩ : TotalSpace ℂ E.bundle.E) := by
  exact (E.continuous_op (s.sectionLift e)).congr fun p =>
    (op_mk_eq E (s.sectionLift e) _ p.snd).symm

/-- A bundle for the lattice symmetry as one for the point group. -/
def toPointBundle (E : TwistedBundle σ.twist) : TwistedBundle s.twist where
  bundle := E.bundle
  op e {_ _} h := s.toPointOp E e h
  op_mul e e' {_ _ _} h h' h'' v := s.toPointOp_mul E e e' h h' h'' v
  op_inl z {_} h v := s.toPointOp_inl E z h v
  op_lift _ {_} h v := s.toPointOp_one E h v
  continuous_op e := s.continuous_toPointOp E e

/-- The phase of an element at its target. -/
def phase (g : σ.sym) (y : σ.Torus) : ℂ := (y (s.transPart g) : Circle)

/-- The map of a lattice element on a bundle for the point group. -/
def ofPointOp (E : TwistedBundle s.twist) (e : σ.extension.carrier) {x y : s.twist.space}
    (h : y = σ.momentumAct (σ.extension.ext.rightHom e) x) :
    E.bundle.E x →ₛₗ[signConj (σ.antiunitary (σ.extension.ext.rightHom e))] E.bundle.E y where
  toFun v := s.phase (σ.extension.ext.rightHom e) y •
    E.op (s.map e) (h.trans (s.act_map e x).symm) v
  map_add' v w := by rw [map_add, smul_add]
  map_smul' r v := by
    rw [LinearMap.map_smulₛₗ, smul_comm]
    congr 2
    exact congrArg signConj ((congrArg s.antiunitary (s.rightHom_map e)).trans
      (s.antiunitary_proj _).symm)

/-- The maps of lattice elements multiply. -/
lemma ofPointOp_mul (E : TwistedBundle s.twist) (e e' : σ.extension.carrier)
    {x y z : s.twist.space} (h : y = σ.momentumAct (σ.extension.ext.rightHom e') x)
    (h' : z = σ.momentumAct (σ.extension.ext.rightHom e) y)
    (h'' : z = σ.momentumAct (σ.extension.ext.rightHom (e * e')) x) (v : E.bundle.E x) :
    s.ofPointOp E (e * e') h'' v = s.ofPointOp E e h' (s.ofPointOp E e' h v) := by
  have hm : s.map (e * e') = s.map e * s.map e' := map_mul _ _ _
  show s.phase _ z • E.op (s.map (e * e')) _ v =
    s.phase _ z • E.op (s.map e) _ (s.phase _ y • E.op (s.map e') _ v)
  rw [LinearMap.map_smulₛₗ, smul_smul, op_eq_of_eq E hm _
    (hm ▸ h''.trans (s.act_map (e * e') x).symm)]
  refine congrArg₂ _ ?_ (E.op_mul _ _ _ _ _ v)
  show s.phase _ z = _ * signConj (s.antiunitary (s.extension.ext.rightHom (s.map e))) _
  rw [s.rightHom_map, ← s.antiunitary_proj]
  simp only [phase, signConj_coe_circle, ← Circle.coe_mul, map_mul, h']
  exact congrArg _ (s.eval_transPart_mul _ _ y)

/-- The circle acts by scalars. -/
lemma ofPointOp_inl (E : TwistedBundle s.twist) (z : Circle) {x : s.twist.space}
    (h : x = σ.momentumAct (σ.extension.ext.rightHom (σ.extension.ext.inl z)) x)
    (v : E.bundle.E x) : s.ofPointOp E (σ.extension.ext.inl z) h v = (z : ℂ) • v := by
  show s.phase _ x • E.op (s.map (σ.extension.ext.inl z)) _ v = (z : ℂ) • v
  rw [op_eq_of_eq E (s.map_inl z) _ (s.twist.liftAct_inl z x).symm]
  refine (congrArg₂ _ ?_ (E.op_inl z _ v)).trans (one_smul ℂ _)
  have h1 : s.transPart (σ.extension.ext.rightHom (σ.extension.ext.inl z)) = 1 := by
    rw [σ.extension.ext.rightHom_inl, ← map_one s.sec, s.transPart_sec]
  show ((BrillouinTorus.eval (s.transPart _) x : Circle) : ℂ) = 1
  rw [h1]
  exact congrArg Circle.coeHom (MonoidHom.map_one (x : σ.translations →* Circle))

/-- A lifted translation acts by its phase. -/
lemma ofPointOp_splitting (E : TwistedBundle s.twist) (n : σ.translations) {x : s.twist.space}
    (h : x = σ.momentumAct (σ.extension.ext.rightHom (σ.splitting n)) x) (v : E.bundle.E x) :
    s.ofPointOp E (σ.splitting n) h v = ((BrillouinTorus.eval n x : Circle) : ℂ) • v := by
  show s.phase _ x • E.op (s.map (σ.splitting n)) _ v = _
  have h1 : x = s.twist.liftAct 1 x := by
    show x = s.twist.act (s.twist.extension.ext.rightHom 1) x
    rw [map_one, s.twist.act_one]
  rw [op_eq_of_eq E (s.map_splitting n) _ h1]
  refine (congrArg _ (KTheory.op_one E h1 v)).trans ?_
  show ((BrillouinTorus.eval (s.transPart _) x : Circle) : ℂ) • v = _
  rw [σ.rightHom_splitting, s.transPart_translation]

/-- A lattice element acts continuously. -/
lemma continuous_ofPointOp [CompactSpace s.twist.space] [T2Space s.twist.space]
    (E : TwistedBundle s.twist) (e : σ.extension.carrier) :
    Continuous fun p : TotalSpace ℂ E.bundle.E =>
      (⟨σ.momentumAct (σ.extension.ext.rightHom e) p.proj, s.ofPointOp E e rfl p.snd⟩ :
        TotalSpace ℂ E.bundle.E) := by
  have hc : Continuous fun y : s.twist.space => s.phase (σ.extension.ext.rightHom e) y :=
    continuous_subtype_val.comp (BrillouinTorus.eval _).continuous
  exact ((continuous_smul_fibre E.bundle hc).comp (E.continuous_op (s.map e))).congr fun p =>
    congrArg (fun z : TotalSpace ℂ E.bundle.E => (⟨z.proj,
      s.phase (σ.extension.ext.rightHom e) z.proj • z.snd⟩ : TotalSpace ℂ E.bundle.E))
      (op_mk_eq E (s.map e) ((s.act_map e p.proj).symm) p.snd).symm

/-- A bundle for the point group as one for the lattice symmetry. -/
def ofPointBundle [CompactSpace s.twist.space] [T2Space s.twist.space]
    (E : TwistedBundle s.twist) : TwistedBundle σ.twist where
  bundle := E.bundle
  op e {_ _} h := s.ofPointOp E e h
  op_mul e e' {_ _ _} h h' h'' v := s.ofPointOp_mul E e e' h h' h'' v
  op_inl z {_} h v := s.ofPointOp_inl E z h v
  op_lift n {_} h v := s.ofPointOp_splitting E n h v
  continuous_op e := s.continuous_ofPointOp E e

/-- The parity of a lift over the section. -/
lemma hamiltonian_sectionLift (e : s.extension.carrier) :
    ((σ.hamiltonian (σ.extension.ext.rightHom (s.sectionLift e)) : ℤ) : ℂ) =
      ((s.hamiltonian (s.extension.ext.rightHom e) : ℤ) : ℂ) := by
  rw [s.hamiltonian_proj, s.rightHom_sectionLift, s.proj_sec]

/-- The parity of an image. -/
lemma hamiltonian_map (e : σ.extension.carrier) :
    ((s.hamiltonian (s.extension.ext.rightHom (s.map e)) : ℤ) : ℂ) =
      ((σ.hamiltonian (σ.extension.ext.rightHom e) : ℤ) : ℂ) := by
  rw [s.rightHom_map, ← s.hamiltonian_proj]

/-- Maps that an image intertwines up to a number are intertwined by the element. -/
lemma ofPointOp_comm (E : TwistedBundle s.twist) (e : σ.extension.carrier)
    {x y : s.twist.space} (h : y = σ.momentumAct (σ.extension.ext.rightHom e) x)
    (A : E.bundle.E x →ₗ[ℂ] E.bundle.E x) (B : E.bundle.E y →ₗ[ℂ] E.bundle.E y) (c : ℂ)
    (v : E.bundle.E x)
    (hAB : E.op (s.map e) (h.trans (s.act_map e x).symm) (A v) =
      c • B (E.op (s.map e) (h.trans (s.act_map e x).symm) v)) :
    s.ofPointOp E e h (A v) = c • B (s.ofPointOp E e h v) := by
  show s.phase _ y • E.op (s.map e) _ (A v) = c • B (s.phase _ y • E.op (s.map e) _ v)
  rw [hAB, map_smul, smul_comm]

/-- A gradation for the lattice symmetry as one for the point group. -/
def toPointGradation {E : TwistedBundle σ.twist} (η : E.Gradation) :
    (s.toPointBundle E).Gradation where
  toFun := η.toFun
  toFun_toFun := η.toFun_toFun
  continuous_toFun := η.continuous_toFun
  op_toFun e {_ _} _ v :=
    (η.op_toFun _ _ v).trans (congrArg₂ _ (s.hamiltonian_sectionLift e) rfl)

/-- A graded bundle for the lattice symmetry as one for the point group. -/
abbrev toPoint (T : GradedTwistedBundle σ.twist (.trivial _)) :
    GradedTwistedBundle s.twist (.trivial _) :=
  .ofGradation (s.toPointGradation T.grading)

/-- A gradation for the point group as one for the lattice symmetry. -/
def ofPointGradation [CompactSpace s.twist.space] [T2Space s.twist.space]
    {E : TwistedBundle s.twist} (η : E.Gradation) : (s.ofPointBundle E).Gradation where
  toFun := η.toFun
  toFun_toFun := η.toFun_toFun
  continuous_toFun := η.continuous_toFun
  op_toFun e {x y} h v :=
    s.ofPointOp_comm E e h (η.toFun x) (η.toFun y) _ v
      ((η.op_toFun (s.map e) _ v).trans (congrArg₂ _ (s.hamiltonian_map e) rfl))

/-- A graded bundle for the point group as one for the lattice symmetry. -/
abbrev ofPoint [CompactSpace s.twist.space] [T2Space s.twist.space]
    (T : GradedTwistedBundle s.twist (.trivial _)) : GradedTwistedBundle σ.twist (.trivial _) :=
  .ofGradation (s.ofPointGradation T.grading)

/-- Sum maps are kept. -/
lemma toPointBundle_isSumMap {E F F' : TwistedBundle σ.twist}
    {f : ∀ x, E.bundle.E x ≃ₗ[ℂ] F.bundle.E x × F'.bundle.E x} (h : E.IsSumMap F F' f) :
    (s.toPointBundle E).IsSumMap (s.toPointBundle F) (s.toPointBundle F') f :=
  ⟨h.1, h.2.1, fun _ _ _ _ v => h.2.2 _ _ v⟩

/-- Sum maps are kept. -/
lemma ofPointBundle_isSumMap [CompactSpace s.twist.space] [T2Space s.twist.space]
    {E F F' : TwistedBundle s.twist} {f : ∀ x, E.bundle.E x ≃ₗ[ℂ] F.bundle.E x × F'.bundle.E x}
    (h : E.IsSumMap F F' f) :
    (s.ofPointBundle E).IsSumMap (s.ofPointBundle F) (s.ofPointBundle F') f :=
  ⟨h.1, h.2.1, fun e {_ y} _ v => (sum_map_smul (τ := s.twist) (f y) _ _).trans
    (congrArg₂ Prod.mk (congrArg _ (congrArg Prod.fst (h.2.2 (s.map e) _ v)))
      (congrArg _ (congrArg Prod.snd (h.2.2 (s.map e) _ v))))⟩

/-- Odd automorphisms are kept. -/
lemma toPoint_hasOddInvolution {P : GradedTwistedBundle σ.twist (.trivial _)}
    (h : P.HasOddInvolution) : (s.toPoint P).HasOddInvolution :=
  let ⟨q, hq⟩ := Supplements.hasOddInvolution_iff.1 h
  Supplements.hasOddInvolution_of_gradation (s.toPointGradation q) hq

/-- Odd automorphisms are kept. -/
lemma ofPoint_hasOddInvolution [CompactSpace s.twist.space] [T2Space s.twist.space]
    {P : GradedTwistedBundle s.twist (.trivial _)} (h : P.HasOddInvolution) :
    (s.ofPoint P).HasOddInvolution :=
  let ⟨q, hq⟩ := Supplements.hasOddInvolution_iff.1 h
  Supplements.hasOddInvolution_of_gradation (s.ofPointGradation q) hq

/-- A lattice element acts as its translation part after the lift of its image. -/
lemma op_decomp (E : TwistedBundle σ.twist) (e : σ.extension.carrier) {x y : σ.twist.space}
    (h : y = σ.twist.liftAct e x) (h' : y = σ.twist.liftAct (s.sectionLift (s.map e)) x)
    (v : E.bundle.E x) :
    E.op e h v = s.phase (σ.extension.ext.rightHom e) y •
      E.op (s.sectionLift (s.map e)) h' v := by
  rw [op_eq_of_eq E (s.decomp e).symm h
    (h'.trans (((σ.twist.liftAct_mul _ _ x).trans (σ.twist.liftAct_lift _ _)).symm))]
  exact (E.op_mul _ _ h' (σ.twist.liftAct_lift _ y).symm _ v).trans (E.op_lift _ _ _)

/-- A lift over the section has trivial phase. -/
lemma phase_sectionLift (e : s.extension.carrier) (y : σ.Torus) :
    s.phase (σ.extension.ext.rightHom (s.sectionLift e)) y = 1 := by
  rw [s.rightHom_sectionLift, phase, s.transPart_sec]
  exact congrArg Circle.coeHom (MonoidHom.map_one (y : σ.translations →* Circle))

/-- The transfer to the point group is a restriction along the section. -/
theorem isRestriction_toPoint (T : GradedTwistedBundle σ.twist (.trivial _)) :
    s.IsRestriction T (s.toPoint T) := by
  refine ⟨fun χ => LinearEquiv.refl ℂ
      ((show ComplexVectorBundle σ.Torus from T.toTwistedBundle.bundle).E χ),
    ?_, ?_, fun _ _ => rfl, fun e g he {x y} h h' v => ?_⟩
  · exact @continuous_id _ (T.toTwistedBundle.bundle.totalSpace)
  · exact @continuous_id _ (T.toTwistedBundle.bundle.totalSpace)
  have hes : s.sectionLift (s.map e) = e := s.eq_of_map
    (by rw [s.rightHom_sectionLift, s.rightHom_map, he, s.proj_sec]) (s.map_sectionLift _)
  show T.toTwistedBundle.op (s.sectionLift (s.map e)) _ v = T.toTwistedBundle.op e h v
  exact op_eq_of_eq T.toTwistedBundle hes _ h v

/-- A restriction along the section is isomorphic to the transfer to the point group. -/
theorem iso_toPoint_of_isRestriction {T : GradedTwistedBundle σ.twist (.trivial _)}
    {T' : GradedTwistedBundle s.twist (.trivial _)} (h : s.IsRestriction T T') :
    T'.Iso (s.toPoint T) := by
  obtain ⟨f, hc, hc', hg, ho⟩ := h
  refine ⟨f, ⟨hc, hc', fun e {x y} hxy v => ?_⟩, hg⟩
  have h₁ : y = σ.twist.act (σ.extension.ext.rightHom (s.sectionLift e)) x :=
    hxy.trans (s.act_sectionLift e x).symm
  have h₂ : y = s.twist.act (s.extension.ext.rightHom (s.map (s.sectionLift e))) x :=
    hxy.trans (congrArg (fun z => s.twist.act (s.extension.ext.rightHom z) x)
      (s.map_sectionLift e).symm)
  refine Eq.trans ?_ (ho (s.sectionLift e) _ (s.rightHom_sectionLift e) h₁ h₂ v)
  exact congrArg _ (op_eq_of_eq T'.toTwistedBundle (s.map_sectionLift e).symm hxy h₂ v)

/-- Restricting to the lifts of the point group and extending again changes nothing. -/
lemma isIsoMap_ofPoint_toPoint [CompactSpace s.twist.space] [T2Space s.twist.space]
    (E : TwistedBundle σ.twist) :
    (s.ofPointBundle (s.toPointBundle E)).IsIsoMap E fun _ => LinearEquiv.refl ℂ _ :=
  ⟨continuous_id, continuous_id, fun e {_ _} h v => (s.op_decomp E e h _ v).symm⟩

/-- Extending to the lattice symmetry and restricting again changes nothing. -/
lemma isIsoMap_toPoint_ofPoint [CompactSpace s.twist.space] [T2Space s.twist.space]
    (E : TwistedBundle s.twist) :
    (s.toPointBundle (s.ofPointBundle E)).IsIsoMap E fun _ => LinearEquiv.refl ℂ _ :=
  ⟨continuous_id, continuous_id, fun e {_ y} h v => (congrArg₂ _ (s.phase_sectionLift e y)
    (op_eq_of_eq E (s.map_sectionLift e) _ h v)).trans (one_smul ℂ _)⟩

/-- The classes of graded bundles for a symmorphic lattice symmetry are those for its point group:
there is one and only one isomorphism that sends a bundle to its restriction along the section. -/
theorem existsUnique_moduleClasses_addEquiv [CompactSpace σ.Torus] [T2Space σ.Torus] :
    ∃! ρ : ModuleClasses σ.twist ≃+ ModuleClasses s.twist,
      ∀ (T : GradedTwistedBundle σ.twist (.trivial _))
        (T' : GradedTwistedBundle s.twist (.trivial _)),
        s.IsRestriction T T' → ρ (ModuleClasses.mk T) = ModuleClasses.mk T' := by
  have : CompactSpace s.twist.space := ‹CompactSpace σ.Torus›
  have : T2Space s.twist.space := ‹T2Space σ.Torus›
  let F : ModuleClasses σ.twist →+ ModuleClasses s.twist :=
    ModuleClasses.liftHom (fun T => ModuleClasses.mk (s.toPoint T))
      (fun P Q R h => by
        obtain ⟨f, hf, hg⟩ := Supplements.isDirectSum_iff.1 h
        exact ModuleClasses.mk_of_isDirectSum
          (Supplements.isDirectSum_iff.2 ⟨f, s.toPointBundle_isSumMap hf, hg⟩))
      fun P h => ModuleClasses.mk_of_hasOddInvolution (s.toPoint_hasOddInvolution h)
  let G : ModuleClasses s.twist →+ ModuleClasses σ.twist :=
    ModuleClasses.liftHom (fun T => ModuleClasses.mk (s.ofPoint T))
      (fun P Q R h => by
        obtain ⟨f, hf, hg⟩ := Supplements.isDirectSum_iff.1 h
        exact ModuleClasses.mk_of_isDirectSum
          (Supplements.isDirectSum_iff.2 ⟨f, s.ofPointBundle_isSumMap hf, hg⟩))
      fun P h => ModuleClasses.mk_of_hasOddInvolution (s.ofPoint_hasOddInvolution h)
  have hF : ∀ T, F (.mk T) = .mk (s.toPoint T) := ModuleClasses.liftHom_mk _ _ _
  have hG : ∀ T, G (.mk T) = .mk (s.ofPoint T) := ModuleClasses.liftHom_mk _ _ _
  refine ⟨F.toAddEquiv G (ModuleClasses.hom_ext fun T => ?_) (ModuleClasses.hom_ext fun T => ?_),
    fun T T' h => (hF T).trans (ModuleClasses.mk_iso (s.iso_toPoint_of_isRestriction h)).symm,
    fun ρ hρ => AddEquiv.toAddMonoidHom_injective (ModuleClasses.hom_ext fun T =>
      (hρ T _ (s.isRestriction_toPoint T)).trans (hF T).symm)⟩
  · rw [AddMonoidHom.comp_apply, hF, hG]
    exact ModuleClasses.mk_iso ⟨_, s.isIsoMap_ofPoint_toPoint _, fun _ _ => rfl⟩
  · rw [AddMonoidHom.comp_apply, hG, hF]
    exact ModuleClasses.mk_iso ⟨_, s.isIsoMap_toPoint_ofPoint _, fun _ _ => rfl⟩

/-- Twisted K-theory of a symmorphic lattice symmetry is that of its point group, by restricting the
action of a bundle along the section. -/
theorem exists_karoubiK_addEquiv [CompactSpace σ.Torus] [T2Space σ.Torus] :
    ∃ ρ : KaroubiK σ.twist ≃+ KaroubiK s.twist,
      ∀ (T : GradedTwistedBundle σ.twist (.trivial _))
        (T' : GradedTwistedBundle s.twist (.trivial _)),
        s.IsRestriction T T' → ρ (KaroubiK.ofGraded T) = KaroubiK.ofGraded T' := by
  have : CompactSpace s.twist.space := ‹CompactSpace σ.Torus›
  have : T2Space s.twist.space := ‹T2Space σ.Torus›
  let F : KaroubiK σ.twist →+ KaroubiK s.twist :=
    KaroubiK.liftHom
      (fun T => .mk ⟨_, s.toPointGradation T.first, s.toPointGradation T.second⟩)
      (fun P Q R ⟨f, hf, h₁, h₂⟩ =>
        KaroubiK.mk_of_isDirectSum ⟨f, s.toPointBundle_isSumMap hf, h₁, h₂⟩)
      fun P ⟨a, ha, h₀, h₁⟩ => KaroubiK.mk_eq_zero
        ⟨fun t => s.toPointGradation (a t), ha, congrArg _ h₀, congrArg _ h₁⟩
  let G : KaroubiK s.twist →+ KaroubiK σ.twist :=
    KaroubiK.liftHom
      (fun T => .mk ⟨_, s.ofPointGradation T.first, s.ofPointGradation T.second⟩)
      (fun P Q R ⟨f, hf, h₁, h₂⟩ =>
        KaroubiK.mk_of_isDirectSum ⟨f, s.ofPointBundle_isSumMap hf, h₁, h₂⟩)
      fun P ⟨a, ha, h₀, h₁⟩ => KaroubiK.mk_eq_zero
        ⟨fun t => s.ofPointGradation (a t), ha, congrArg _ h₀, congrArg _ h₁⟩
  have hF : ∀ T, F (.mk T) = .mk ⟨_, s.toPointGradation T.first, s.toPointGradation T.second⟩ :=
    KaroubiK.liftHom_mk _ _ _
  have hG : ∀ T, G (.mk T) = .mk ⟨_, s.ofPointGradation T.first, s.ofPointGradation T.second⟩ :=
    KaroubiK.liftHom_mk _ _ _
  refine ⟨F.toAddEquiv G (KaroubiK.hom_ext fun T => ?_) (KaroubiK.hom_ext fun T => ?_),
    fun T T' h => ?_⟩
  · rw [AddMonoidHom.comp_apply, hF, hG]
    exact KaroubiK.mk_iso ⟨_, s.isIsoMap_ofPoint_toPoint _, fun _ _ => rfl, fun _ _ => rfl⟩
  · rw [AddMonoidHom.comp_apply, hG, hF]
    exact KaroubiK.mk_iso ⟨_, s.isIsoMap_toPoint_ofPoint _, fun _ _ => rfl, fun _ _ => rfl⟩
  · obtain ⟨f, hf, hg⟩ := s.iso_toPoint_of_isRestriction h
    exact (hF _).trans (KaroubiK.mk_iso ⟨f, hf, hg, fun x v =>
      (map_neg (f x) _).trans (congrArg _ (hg x v))⟩).symm

end LatticeSymmetry.Symmorphic

end AltlandZirnbauer

end
