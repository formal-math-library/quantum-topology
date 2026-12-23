import Canon.Bridge.Proofs.DerivedGeometry.ProperPushforward.IndExtension
import Canon.Bridge.Proofs.InfinityCat.IndCompletion.DetectsIso
import Canon.Lemmas.InfinityCat.CoreflectionRestrictionAdjoint

/-!
# The dualising object as the value of the upper shriek

Let `ε` map the pushforward of a coherent sheaf `ω` to a coherent sheaf `O` so that `ω` represents
the maps from pushforwards of coherent sheaves to `O`.  Every right adjoint of the pushforward of
ind-coherent sheaves then carries `O` to `ω`: the coherent sheaves detect isomorphisms of
ind-coherent ones (Gaitsgory–Rozenblyum, *A study in derived algebraic geometry* I.4, 5.1).

## Main results

* `DerivedGeometry.Prestack.nonempty_iso_of_pairing`
-/

universe u

open CategoryTheory SSet Simplicial InfinityCat Opposite

namespace DerivedGeometry.Prestack

variable {k : Type u} [Field k] [CharZero k] {X Y : Prestack k} {IX IY : SSet.QCat.{u + 1}}
  {jX : coherentSheaves X ⟶ IX.obj} {jY : coherentSheaves Y ⟶ IY.obj}

/-- **The upper shriek of a dualised object.**  If `ω` represents the maps from pushforwards of
coherent sheaves to `O`, every right adjoint of the pushforward of ind-coherent sheaves carries
`O` to `ω`. -/
theorem nonempty_iso_of_pairing (hX : IsSchemeAlmostFiniteType X) (hjX : IsIndCompletion.{u} jX)
    (hjY : IsIndCompletion.{u} jY) {fqc : (QCoh X : SSet.{u + 1}) ⟶ (QCoh Y : SSet.{u + 1})}
    {fc : coherentSheaves X ⟶ coherentSheaves Y}
    (hfc : fc ≫ coherentSheavesIncl Y = coherentSheavesIncl X ≫ fqc) {Ff : IX ⟶ IY}
    (hF : IsFilteredExtension.{u} jX (fc ≫ jY) Ff.hom) {ω : (coherentSheaves X) _⦋0⦌}
    {O : (coherentSheaves Y) _⦋0⦌} (ε : hoObj (fqc.app _ ω.1) ⟶ hoObj O.1)
    (hε : ∀ c : (coherentSheaves X) _⦋0⦌, Function.Bijective fun g : hoObj c.1 ⟶ hoObj ω.1 =>
      (hoFunctor.map fqc).toFunctor.map g ≫ ε)
    {Gf : IY ⟶ IX} (Af : InfinityCat.Adjunction Ff Gf) :
    Nonempty (hoObj (Gf.hom.app _ (jY.app _ O)) ≅ hoObj (jX.app _ ω)) := by
  have := quasicategory_qcoh X
  have := quasicategory_qcoh Y
  obtain ⟨hCX, -, hsX, S, _, hS⟩ := isStableCategory_coherentSheaves hX
  have := hCX.quasicategory
  have : SSet.Quasicategory (coherentSheaves Y) := hjY.fst
  obtain ⟨hIX, -, -⟩ := hjX.isStableCategory_of_hasSmallFillers hCX hsX S hS
  obtain ⟨iX⟩ := nonempty_fullyFaithful_hoFunctor (InfinityCat.isFullyFaithful_fullSubcomplex_ι
    (X := (QCoh X : SSet.{u + 1})) (coherentObjects X)).toQuasicategory
  obtain ⟨iY⟩ := nonempty_fullyFaithful_hoFunctor (InfinityCat.isFullyFaithful_fullSubcomplex_ι
    (X := (QCoh Y : SSet.{u + 1})) (coherentObjects Y)).toQuasicategory
  let Q := (hoFunctor.map fqc).toFunctor
  let I := (hoFunctor.map (coherentSheavesIncl X)).toFunctor
  let I' := (hoFunctor.map (coherentSheavesIncl Y)).toFunctor
  let fh := (hoFunctor.map fc).toFunctor
  let e : I ⋙ Q ≅ fh ⋙ I' := eqToIso
    ((congrArg Cat.Hom.toFunctor (hoFunctor.map_comp _ _)).symm.trans
      ((congrArg (fun p => (hoFunctor.map p).toFunctor) hfc).symm.trans
        (congrArg Cat.Hom.toFunctor (hoFunctor.map_comp _ _))))
  let ε' : fh.obj (hoObj ω) ⟶ hoObj O := iY.preimage (e.inv.app (hoObj ω) ≫ ε)
  refine hjX.nonempty_iso_rightAdjoint hjY hCX hIX Af hF.2 ε' fun c => ?_
  refine (Function.Bijective.of_comp_iff' iY.homEquiv.bijective _).1 ?_
  have h₁ : Function.Bijective fun g : hoObj c ⟶ hoObj ω =>
      e.inv.app (hoObj c) ≫ (Q.map (I.map g) ≫ ε) :=
    ((e.app (hoObj c)).homFromEquiv (Z := I'.obj (hoObj O))).bijective.comp
      ((hε c).comp iX.homEquiv.bijective)
  refine (congrArg Function.Bijective (funext fun g => ?_)).mp h₁
  refine Eq.trans ?_ ((congrArg (I'.map (fh.map g) ≫ ·) (iY.map_preimage _).symm).trans
    (I'.map_comp (fh.map g) ε').symm)
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ ε) (e.inv.naturality g).symm).trans (Category.assoc _ _ _))

end DerivedGeometry.Prestack
