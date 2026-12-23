import Canon.DerivedGeometry.DG.HomComplex
import Canon.DerivedGeometry.DG.Homology

/-!
# The action of homology in degree zero

Over a commutative dg algebra `R` the classes of degree zero act on the homology of every dg
module and on the homology of every complex of maps, by multiplication.

## Main definitions

* `DerivedGeometry.DGModule.scalarCycle N a`: multiplication by a cycle of degree zero;
* `DerivedGeometry.DGModule.homologyModule`: `Hₙ(N)` as a module over `H₀(R)`;
* `DerivedGeometry.DGModule.homHomologyModule`: the homology of maps as a module over `H₀(R)`.
-/

universe u

open CategoryTheory

namespace DerivedGeometry.DGModule

variable {k : Type u} [CommRing k] {R : CommDGAlgCat.{u} k} (M N : DGModule R.obj)

lemma smul_comm_of_mem_zero {a : R.obj.carrier} (ha : a ∈ R.obj.deg 0) (b : R.obj.carrier)
    (x : N.carrier) : a • b • x = b • a • x := by
  induction b using DirectSum.Decomposition.inductionOn R.obj.deg with
  | zero => simp
  | add b c hb hc => simp [add_smul, hb, hc]
  | @homogeneous e b =>
    rw [smul_smul, R.property ha b.2, zero_mul, Int.negOnePow_zero, Units.val_one, one_smul,
      mul_smul]

/-- Multiplication by a cycle of degree zero, as a cycle of maps of degree zero. -/
def scalarCycle (a : CommDGAlgCat.zeroCycles R) : homCycles N N 0 :=
  ⟨DistribSMul.toAddMonoidHom N.carrier a.1,
    ⟨fun {m x} hx => by
      rw [add_zero, ← zero_add m]
      exact N.smul_mem a.2.1 hx,
    fun {e b} _ x => by
      rw [zero_mul, Int.negOnePow_zero, Units.val_one, one_smul]
      exact smul_comm_of_mem_zero N a.2.1 b x⟩, by
    change homD N N 0 (DistribSMul.toAddMonoidHom N.carrier a.1) = 0
    ext x
    simp [N.d_smul x a.2.1, a.2.2]⟩

/-- Multiplication on the homology of maps by cycles of degree zero. -/
def cyclesAction (n : ℤ) :
    CommDGAlgCat.zeroCycles R →+* AddMonoid.End (homHomology M N n) where
  toFun a := homComp (add_zero n) (homClass (scalarCycle N a))
  map_one' := QuotientAddGroup.addMonoidHom_ext _ (AddMonoidHom.ext fun f => congrArg homClass
    (Subtype.ext (AddMonoidHom.ext fun x => one_smul R.obj.carrier (f.1 x))))
  map_zero' := QuotientAddGroup.addMonoidHom_ext _ (AddMonoidHom.ext fun f => congrArg homClass
    (Subtype.ext (AddMonoidHom.ext fun x => zero_smul R.obj.carrier (f.1 x))))
  map_mul' a b := QuotientAddGroup.addMonoidHom_ext _ (AddMonoidHom.ext fun f => congrArg homClass
    (Subtype.ext (AddMonoidHom.ext fun x => mul_smul a.1 b.1 (f.1 x))))
  map_add' a b := QuotientAddGroup.addMonoidHom_ext _ (AddMonoidHom.ext fun f => congrArg homClass
    (Subtype.ext (AddMonoidHom.ext fun x => add_smul a.1 b.1 (f.1 x))))

lemma scalarCycle_mem_boundaries {a : CommDGAlgCat.zeroCycles R}
    (ha : a ∈ CommDGAlgCat.zeroBoundaries R) : (scalarCycle N a).1 ∈ homBoundaries N N 0 := by
  obtain ⟨y, hy, e⟩ := ha
  refine ⟨DistribSMul.toAddMonoidHom N.carrier y, ⟨fun {m x} hx => ?_, fun {f b} hb x => ?_⟩,
    AddMonoidHom.ext fun x => ?_⟩
  · rw [zero_add, add_comm]
    exact N.smul_mem hy hx
  · change y • b • x = _ • (b • y • x)
    rw [smul_smul, R.property hy hb, smul_assoc, mul_smul, zero_add]
  · simp [scalarCycle, N.d_smul x hy, e]

lemma cyclesAction_eq_zero (n : ℤ) {a : CommDGAlgCat.zeroCycles R}
    (ha : a ∈ CommDGAlgCat.zeroBoundaries R) : cyclesAction M N n a = 0 := by
  change homComp (add_zero n) (homClass (scalarCycle N a)) = 0
  rw [show homClass (scalarCycle N a) = 0 from
    (QuotientAddGroup.eq_zero_iff _).2 (scalarCycle_mem_boundaries N ha)]
  exact map_zero _

/-- The homology of maps of degree `n` as a module over `H₀(R)`: a class acts on the values.

See more: standard textbooks -/
noncomputable instance homHomologyModule (n : ℤ) :
    Module (CommDGAlgCat.zeroHomology R) (homHomology M N n) :=
  Module.compHom _ (Ideal.Quotient.lift (CommDGAlgCat.zeroBoundaries R) (cyclesAction M N n)
    fun _ ha => cyclesAction_eq_zero M N n ha)

lemma mk_smul_homClass (n : ℤ) (a : CommDGAlgCat.zeroCycles R) (f : homCycles M N n) :
    CommDGAlgCat.toZeroHomology R a • homClass f =
      homClass ⟨(scalarCycle N a).1.comp f.1,
        comp_mem_homCycles (add_zero n) (scalarCycle N a).2 f.2⟩ :=
  rfl

/-- Multiplication on the cycles of a module by cycles of degree zero. -/
def onCycles (n : ℤ) (a : CommDGAlgCat.zeroCycles R) : N.cycles n →+ N.homology n :=
  AddMonoidHom.mk' (fun x => QuotientAddGroup.mk (⟨a.1 • x.1,
    by simpa using N.smul_mem a.2.1 x.2.1, by
      change N.d (a.1 • x.1) = 0
      simp [N.d_smul x.1 a.2.1, a.2.2, show N.d x.1 = 0 from x.2.2]⟩ : N.cycles n))
    fun x y => congrArg QuotientAddGroup.mk (Subtype.ext (smul_add a.1 x.1 y.1))

/-- Multiplication on the homology of a module by cycles of degree zero. -/
def homologyCyclesAction (n : ℤ) :
    CommDGAlgCat.zeroCycles R →+* AddMonoid.End (N.homology n) where
  toFun a := QuotientAddGroup.lift _ (onCycles N n a) fun x hx => by
    obtain ⟨y, hy, e⟩ := AddSubgroup.mem_map.1 hx
    exact (QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.mem_map.2 ⟨a.1 • y,
      by simpa using N.smul_mem a.2.1 hy, by
        simp [N.d_smul y a.2.1, a.2.2, show N.d y = x.1 from e]⟩)
  map_one' := QuotientAddGroup.addMonoidHom_ext _ (AddMonoidHom.ext fun x =>
    congrArg QuotientAddGroup.mk (Subtype.ext (one_smul R.obj.carrier x.1)))
  map_zero' := QuotientAddGroup.addMonoidHom_ext _ (AddMonoidHom.ext fun x =>
    congrArg QuotientAddGroup.mk (Subtype.ext (zero_smul R.obj.carrier x.1)))
  map_mul' a b := QuotientAddGroup.addMonoidHom_ext _ (AddMonoidHom.ext fun x =>
    congrArg QuotientAddGroup.mk (Subtype.ext (mul_smul a.1 b.1 x.1)))
  map_add' a b := QuotientAddGroup.addMonoidHom_ext _ (AddMonoidHom.ext fun x =>
    congrArg QuotientAddGroup.mk (Subtype.ext (add_smul a.1 b.1 x.1)))

lemma homologyCyclesAction_eq_zero (n : ℤ) {a : CommDGAlgCat.zeroCycles R}
    (ha : a ∈ CommDGAlgCat.zeroBoundaries R) : homologyCyclesAction N n a = 0 := by
  obtain ⟨y, hy, e⟩ := ha
  refine QuotientAddGroup.addMonoidHom_ext _ (AddMonoidHom.ext fun x => ?_)
  exact (QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.mem_map.2 ⟨y • x.1,
    by simpa [add_comm n] using N.smul_mem hy x.2.1, by
      simp [N.d_smul x.1 hy, e, show N.d x.1 = 0 from x.2.2]⟩)

/-- The homology of a dg module in degree `n` as a module over `H₀(R)`.

See more: standard textbooks -/
noncomputable instance homologyModule (n : ℤ) :
    Module (CommDGAlgCat.zeroHomology R) (N.homology n) :=
  Module.compHom _ (Ideal.Quotient.lift (CommDGAlgCat.zeroBoundaries R) (homologyCyclesAction N n)
    fun _ ha => homologyCyclesAction_eq_zero N n ha)

end DerivedGeometry.DGModule
