import Canon.InfinityCat.Equivalence
import Canon.Lemmas.DerivedGeometry.AffineOpens
import Canon.Lemmas.DerivedGeometry.AnimatedDG.GroundInitial
import Canon.Lemmas.DerivedGeometry.HomotopyGroups.ToAnimatedHomology
import Canon.Lemmas.DerivedGeometry.IndCoherent.CoherentRetract
import Canon.Lemmas.DerivedGeometry.QCohPullback
import Canon.Lemmas.DerivedGeometry.StructureSheafHomology
import Canon.Lemmas.DerivedGeometry.ZeroSheaf
import Canon.Lemmas.InfinityCat.AdjunctionIdRetract

/-!
# Two coherent sheaves on the spectrum of a field

On the spectrum of the animated algebra of a field of characteristic zero the zero sheaf and the
structure sheaf are coherent, and the second is no retract of the first.  So the constant functor
at zero restricts no right adjoint of the identity.

## Main results

* `DerivedGeometry.GroundSpectrum.zeroSheaf_mem_coherentObjects`;
* `DerivedGeometry.GroundSpectrum.structureSheaf_mem_coherentObjects`;
* `DerivedGeometry.GroundSpectrum.isEmpty_retract_structureSheaf_zeroSheaf`;
* `DerivedGeometry.GroundSpectrum.not_areNaturallyEquivalent_zero`.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat CommDGAlgCat

noncomputable section

namespace DerivedGeometry.GroundSpectrum

/-- The zero sheaf is coherent. -/
theorem zeroSheaf_mem_coherentObjects {k : Type u} [CommRing k] [Algebra ℚ k] (Y : Prestack k) :
    Prestack.zeroSheaf Y ∈ Prestack.coherentObjects Y := by
  have h : ∀ y a, Subsingleton
      ((Prestack.valueTuple Y (Prestack.zeroSheaf Y) y).obj a).toDGModule.carrier := fun y => by
    rw [Prestack.valueTuple, Prestack.evaluation_zeroSheaf]
    exact fun a => (⟨fun _ _ => Finsupp.ext fun i : PEmpty.{u + 1} => i.elim⟩ :
      Subsingleton (PEmpty.{u + 1} →₀ _))
  exact ⟨⟨0, 0, fun y _ a n _ x _ => (h y a).elim 0 x ▸ zero_mem _⟩,
    fun y _ a n => ⟨∅, by simp, fun x _ => (h y a).elim 0 x ▸ zero_mem _⟩⟩

/-- The zero sheaf, as a coherent sheaf. -/
abbrev zeroCoherent {k : Type u} [CommRing k] [Algebra ℚ k] (Y : Prestack k) :
    Prestack.coherentSheaves Y _⦋0⦌ :=
  ⟨Prestack.zeroSheaf Y,
    (vertex_mem_fullSubcomplex_iff _).2 (zeroSheaf_mem_coherentObjects Y)⟩

variable (k : Type u) [Field k] [Algebra ℚ k]

/-- The components of the animated algebra of the field are the field. -/
theorem bijective_algebraMap_piZero : Function.Bijective (algebraMap k
    ((animatedAlgebras.piZeroChain
      ((toAnimated k).app _ (algebraVertex (groundSemifree k)))).obj (0 : Fin 1))) :=
  bijective_algebraMap_piZeroObj_ground k

/-- The animated algebra of the field has no higher homotopy. -/
theorem subsingleton_homotopyGroup (n : ℕ) (hn : 0 < n) :
    Subsingleton (animatedAlgebras.homotopyGroup n
      ((toAnimated k).app _ (algebraVertex (groundSemifree k))) (0 : Fin 1)) := by
  refine subsingleton_of_forall_eq 0 fun x => ?_
  obtain ⟨h, rfl⟩ :=
    (homotopyGroupEquiv (algebraVertex (groundSemifree k)) (0 : Fin 1) n).surjective x
  obtain ⟨c, rfl⟩ := toHomologyModule_surjective _ h
  have hc : c.1 = 0 := eq_zero_of_mem_groundDeg k (Int.natCast_ne_zero.2 hn.ne') c.2.1
  rw [show c = 0 from Subtype.ext hc, map_zero]
  exact AddEquiv.map_zero _

/-- The affine opens of the spectrum of the field have discrete algebras. -/
theorem isTruncated_spec : ∀ y, Prestack.IsAffineOpenPoint
      (Prestack.Spec ((toAnimated k).app _ (algebraVertex (groundSemifree k)))) y →
    animatedAlgebras.IsTruncated 0
      ((Prestack.Spec ((toAnimated k).app _ (algebraVertex (groundSemifree k)))).proj.app _ y) := by
  have := animatedAlgebras.quasicategory k
  intro y hy m hm
  obtain ⟨P, hP, hyP, hinit⟩ := hy
  have hF : IsField ((animatedAlgebras.piZeroChain
      ((toAnimated k).app _ (algebraVertex (groundSemifree k)))).obj (0 : Fin 1)) :=
    MulEquiv.isField (Field.toIsField k)
      (RingEquiv.ofBijective _ (bijective_algebraMap_piZero k)).symm.toMulEquiv
  rcases AffineOpens.empty_or_invertible
      (x := Prestack.Spec.identityPoint ((toAnimated k).app _ (algebraVertex (groundSemifree k))))
      (HomInitial.isStronglyInitial_identity _)
      (by rw [Prestack.Spec.proj_identityPoint]; exact hF) hP hyP hinit with h | ⟨e, he⟩
  · exact Module.subsingleton ((animatedAlgebras.piZeroChain
      ((Prestack.Spec _).proj.app _ y)).obj (0 : Fin 1)) _
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  have key : ∀ {v w : (animatedAlgebras k) _⦋0⦌} (e : Edge v w), IsInvertibleEdge e →
      v = (toAnimated k).app _ (algebraVertex (groundSemifree k)) →
      Subsingleton (animatedAlgebras.homotopyGroup (m + 1) w (0 : Fin 1)) := by
    rintro v w e he rfl
    exact AffineOpens.subsingleton_homotopyGroup_of_invertible e he
      (bijective_algebraMap_piZero k).2 (subsingleton_homotopyGroup k (m + 1) m.succ_pos)
  exact key e he (Prestack.Spec.proj_identityPoint _)

/-- The structure sheaf of the spectrum of the field is coherent. -/
theorem structureSheaf_mem_coherentObjects :
    Prestack.structureSheaf (Prestack.Spec ((toAnimated k).app _
        (algebraVertex (groundSemifree k)))) ∈
      Prestack.coherentObjects (Prestack.Spec ((toAnimated k).app _
        (algebraVertex (groundSemifree k)))) := by
  refine ⟨⟨0, 0, fun y hy a n hn => ?_⟩, fun y hy a =>
    (Prestack.isCoherent_structureSheaf _ y (isTruncated_spec k _ hy) a).2⟩
  rcases hn with hn | hn
  · exact Prestack.homologyVanishes_structureSheaf_of_neg _ y hn a
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hn.le
    exact Prestack.homologyVanishes_structureSheaf_of_subsingleton _ y
      (isTruncated_spec k _ hy m (by omega)) a

/-- The structure sheaf of the spectrum of the field is no retract of the zero sheaf. -/
theorem isEmpty_retract_structureSheaf_zeroSheaf :
    IsEmpty (Retract
      (SSet.hoObj (Prestack.structureSheaf (Prestack.Spec ((toAnimated k).app _
        (algebraVertex (groundSemifree k))))))
      (SSet.hoObj (Prestack.zeroSheaf (Prestack.Spec ((toAnimated k).app _
        (algebraVertex (groundSemifree k))))))) := by
  refine ⟨fun r => ?_⟩
  let y := Prestack.Spec.dgIdentityPoint (algebraVertex (groundSemifree k))
  have h0 : ∀ a, ((Prestack.valueTuple _ (Prestack.zeroSheaf _) y).obj a).toDGModule.HomologyVanishes
      0 := by
    rw [Prestack.valueTuple, Prestack.evaluation_zeroSheaf]
    exact fun a x _ => ((⟨fun _ _ => Finsupp.ext fun i : PEmpty.{u + 1} => i.elim⟩ :
      Subsingleton (PEmpty.{u + 1} →₀ _))).elim 0 x ▸ zero_mem _
  have h : ∀ a, ((Prestack.valueTuple _ (Prestack.structureSheaf _) y).obj a).toDGModule.HomologyVanishes
      0 :=
    Prestack.forall_valueTuple_of_retract r y (fun M => M.HomologyVanishes 0)
      (fun g g' hg hN => hN.of_maps g g' hg) h0
  rw [Prestack.valueTuple, Prestack.tupleOf_structureSheaf] at h
  obtain ⟨b, hb, hdb⟩ := (SemifreeModule.homologyVanishes_unit_iff _).1 (h (0 : Fin 1)) 1
    (SetLike.one_mem_graded _) (DGAlgCat.d_unit _)
  exact zero_ne_one (α := k) ((map_zero _).symm.trans
    ((congrArg _ (eq_zero_of_mem_groundDeg k one_ne_zero hb).symm).trans hdb))

/-- Pullback of single sheaves along the identity is the identity. -/
theorem underlyingPullback_id {k : Type u} [CommRing k] [Algebra ℚ k] (X : Prestack k) :
    Prestack.underlyingPullback (𝟙 X) = 𝟙 _ := by
  rw [← cancel_mono (Prestack.QCoh X).ι, Prestack.underlyingPullback, Subcomplex.lift_ι,
    Prestack.pullback_id, Category.comp_id, Category.id_comp]

/-- On the spectrum of the field the restriction to coherent sheaves of a right adjoint of
pullback along the identity is not naturally equivalent to the constant functor at zero. -/
theorem not_areNaturallyEquivalent_zero
    {hX : Quasicategory (Prestack.QCoh (Prestack.Spec ((toAnimated k).app _
      (algebraVertex (groundSemifree k)))) : SSet.{u + 1})}
    {fqc : (⟨_, hX⟩ : SSet.QCat.{u + 1}) ⟶ ⟨_, hX⟩}
    (adj : InfinityCat.Adjunction (ObjectProperty.homMk (Prestack.underlyingPullback (𝟙 _)) :
      (⟨_, hX⟩ : SSet.QCat.{u + 1}) ⟶ ⟨_, hX⟩) fqc)
    {fc : Prestack.coherentSheaves _ ⟶ Prestack.coherentSheaves (Prestack.Spec
      ((toAnimated k).app _ (algebraVertex (groundSemifree k))))}
    (hfc : fc ≫ Prestack.coherentSheavesIncl _ = Prestack.coherentSheavesIncl _ ≫ fqc.hom) :
    ¬ AreNaturallyEquivalent (SSet.const (zeroCoherent _)) fc := by
  intro hne
  let S : Prestack.coherentSheaves (Prestack.Spec ((toAnimated k).app _
      (algebraVertex (groundSemifree k)))) _⦋0⦌ :=
    ⟨Prestack.structureSheaf _,
      (vertex_mem_fullSubcomplex_iff _).2 (structureSheaf_mem_coherentObjects k)⟩
  obtain ⟨r⟩ := nonempty_retract_of_adjunction_id adj
    (ObjectProperty.hom_ext _ (underlyingPullback_id _)) (Prestack.structureSheaf _)
  have : Quasicategory (Prestack.coherentSheaves (Prestack.Spec ((toAnimated k).app _
      (algebraVertex (groundSemifree k))))) :=
    @quasicategory_fullSubcomplex _ hX _
  obtain ⟨e⟩ := nonempty_hoObj_iso_of_areNaturallyEquivalent hne S
  let e' := (hoFunctor.map (Prestack.coherentSheavesIncl _)).toFunctor.mapIso e
  have hS : fqc.hom.app _ (Prestack.structureSheaf _) = (fc.app _ S).1 :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app hfc (op ⦋0⦌)) S).symm
  rw [hS] at r
  exact (isEmpty_retract_structureSheaf_zeroSheaf k).false (r.trans (Retract.ofIso e'.symm))

end DerivedGeometry.GroundSpectrum

end
