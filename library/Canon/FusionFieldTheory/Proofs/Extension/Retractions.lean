/-
Two retractions of one weak equivalence give naturally isomorphic functors of paths.
-/
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.PathNaturality
import Canon.Lemmas.HigherCat.WeakEquivalence

/-!
# Two retractions of a weak equivalence

Two retractions of a weak equivalence of Kan complexes are homotopic, so they give naturally
isomorphic functors on arrows of paths, by an isomorphism which is the identity on the image of
the equivalence.

## Main results

* `FusionFieldTheory.Extension.nonempty_iso_map_of_mk_eq`: homotopic maps.
* `FusionFieldTheory.Extension.exists_iso_of_retractions`: **the canonical isomorphism**.
-/

universe u v w

open CategoryTheory Simplicial Opposite HigherCat

noncomputable section

namespace FusionFieldTheory.Extension

variable {A B : SSet.{u}} [SSet.KanComplex A] [SSet.KanComplex B]
  {hA : IsSegalSpace (constSimplicialSpace A)} {hB : IsSegalSpace (constSimplicialSpace B)}

omit [SSet.KanComplex B] in
/-- Maps in one homotopy class give isomorphic functors of paths. -/
theorem nonempty_iso_map_of_mk_eq {f g : B ⟶ A} (h : HomotopyClass.mk f = HomotopyClass.mk g) :
    Nonempty (HoPoint.map (hZ := hB) (hZ' := hA) (constSpaceMap f) ≅
      HoPoint.map (hZ := hB) (hZ' := hA) (constSpaceMap g)) := by
  have key : ∀ f g : B ⟶ A, Relation.EqvGen (fun a b : B ⟶ A => Nonempty (SSet.Homotopy a b)) f g →
      Nonempty (HoPoint.map (hZ := hB) (hZ' := hA) (constSpaceMap f) ≅
        HoPoint.map (hZ := hB) (hZ' := hA) (constSpaceMap g)) := by
    intro f g h
    induction h with
    | refl a => exact ⟨Iso.refl _⟩
    | symm a b _ ih => exact ⟨ih.some.symm⟩
    | trans a b c _ _ ih ih' => exact ⟨ih.some ≪≫ ih'.some⟩
    | rel f g hfg =>
      obtain ⟨H⟩ := hfg
      have := kanComplex_pathSpace A
      let hP : IsSegalSpace (constSimplicialSpace (pathSpace A)) := isSegalSpace_const _
      let Q := HoPoint.map (hZ := hB) (hZ' := hP) (constSpaceMap (homotopyPath H))
      have e : ∀ (i : Fin 2) {k : B ⟶ A}, homotopyPath H ≫ pathSpace.ev A i = k →
          Q ⋙ HoPoint.map (hZ' := hA) (constSpaceMap (pathSpace.ev A i)) =
            HoPoint.map (hZ' := hA) (constSpaceMap k) := fun i k hk => by
        rw [← HoPoint.map_comp, ← Functor.map_comp, hk]
      have ha : ∀ P : HoPoint hP, ∃ a : (HoPoint.map (hZ' := hA)
          (constSpaceMap (pathSpace.ev A 0))).obj P ⟶ (HoPoint.map (hZ' := hA)
            (constSpaceMap (pathSpace.ev A 1))).obj P, HoPoint.arrow a = pathSpaceArrow P.point :=
        fun P => HoPoint.exists_arrow_eq _ (src_pathSpaceArrow _) (tgt_pathSpaceArrow _)
      choose a ha using ha
      have : ∀ P, IsIso (a P) := fun P => HoPoint.isIso_constSpace _
      exact ⟨eqToIso (e 0 (homotopyPath_ev_zero H)).symm ≪≫
        Functor.isoWhiskerLeft Q (NatIso.ofComponents (fun P => asIso (a P)) fun {P R} w =>
          (HoPoint.pathSpaceArrow_natural w _ (ha P) _ (ha R)).symm) ≪≫
        eqToIso (e 1 (homotopyPath_ev_one H))⟩
  exact key f g (HomotopyClass.mk_eq_mk_iff.1 h)

omit [SSet.KanComplex B] in
/-- **The canonical isomorphism.** Two retractions of a weak equivalence give isomorphic functors
of paths, by an isomorphism which is the identity on its image. -/
theorem exists_iso_of_retractions {i : A ⟶ B} (hi : IsWeakEquivalence i) {p q : B ⟶ A}
    (hp : i ≫ p = 𝟙 A) (hq : i ≫ q = 𝟙 A) :
    ∃ θ : HoPoint.map (hZ := hB) (hZ' := hA) (constSpaceMap p) ≅
        HoPoint.map (hZ := hB) (hZ' := hA) (constSpaceMap q),
      ∀ x, ∃ e, θ.hom.app ((HoPoint.map (hZ := hA) (hZ' := hB) (constSpaceMap i)).obj x) =
        eqToHom e := by
  obtain ⟨θ⟩ := nonempty_iso_map_of_mk_eq (hA := hA) (hB := hB) (f := p) (g := q)
    ((hi A).1 (by rw [HomotopyClass.precomp_mk, HomotopyClass.precomp_mk, hp, hq]))
  let P := HoPoint.map (hZ := hB) (hZ' := hA) (constSpaceMap p)
  let Q := HoPoint.map (hZ := hB) (hZ' := hA) (constSpaceMap q)
  let σ := HoPoint.map (hZ := hA) (hZ' := hB) (constSpaceMap i)
  have e : ∀ {k : B ⟶ A}, i ≫ k = 𝟙 A →
      σ ⋙ HoPoint.map (hZ' := hA) (constSpaceMap k) = 𝟭 _ := fun {k} hk => by
    rw [← HoPoint.map_comp, ← Functor.map_comp, hk, CategoryTheory.Functor.map_id, HoPoint.map_id]
  refine ⟨eqToIso (show P = P ⋙ σ ⋙ Q by rw [e hq, Functor.comp_id]) ≪≫
    Functor.isoWhiskerLeft P (Functor.isoWhiskerLeft σ θ.symm) ≪≫
    eqToIso (show P ⋙ σ ⋙ P = P by rw [e hp, Functor.comp_id]) ≪≫ θ, fun x => ⟨?_, ?_⟩⟩
  · exact (Functor.congr_obj (e hp) x).trans (Functor.congr_obj (e hq) x).symm
  · have hx : P.obj (σ.obj x) = x := Functor.congr_obj (e hp) x
    have hy : σ.obj (P.obj (σ.obj x)) = σ.obj x := congrArg σ.obj hx
    have hn : θ.inv.app (σ.obj (P.obj (σ.obj x))) ≫ eqToHom (congrArg P.obj hy) =
        eqToHom (congrArg Q.obj hy) ≫ θ.inv.app (σ.obj x) := by
      rw [← eqToHom_map P hy, ← eqToHom_map Q hy]
      exact (θ.inv.naturality _).symm
    simp only [Iso.trans_hom, NatTrans.comp_app, eqToIso.hom, eqToHom_app,
      Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app, Iso.symm_hom]
    rw [reassoc_of% hn]
    simp [P, Q]

end FusionFieldTheory.Extension
