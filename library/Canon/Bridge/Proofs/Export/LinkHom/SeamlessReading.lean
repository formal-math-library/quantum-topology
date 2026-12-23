/-
The two readings of cobordisms without ends as seamless disoriented surfaces.
-/
import Canon.Bridge.Proofs.Export.LinkHom.PlainSurfaces
import Canon.Lemmas.Export.LinkHom.SeamlessFunctor

/-!
# The two seamless readings agree

The surfaces without seams of the cobordisms of `Cob³/l(∅)` are, renamed, those of the older
development, so the functor that takes them is the reading along it.

## Main results

* `Export.seamlessCob_map_eq_plainHomRead`.
-/

noncomputable section

open CategoryTheory
open scoped Classical
open BarNatan (Cob3l Smoothing Cobordism DottedCobordism otherCob)
open ClarkMorrisonWalker (DisCob DisorientedSmoothing)
open Canon.ClarkMorrisonWalker.DisorientedSurface (plainSurface flatAtom)
open Export.LinkHom (seamlessSurface piecePort circles)

attribute [local instance] ClarkMorrisonWalker.DisorientedSmoothing.circleFintype
  ClarkMorrisonWalker.DisorientedSmoothing.sourceFintype
  ClarkMorrisonWalker.DisorientedSmoothing.sinkFintype

namespace Export

variable {O O' : Smoothing 0}

/-- A port as a circle of one of the ends. -/
def portCircle : BarNatan.Port O O' → O.Loop ⊕ O'.Loop :=
  Sum.elim Fin.elim0 id

/-- The flat piece of a component of a cobordism. -/
def flatPiece (K : Finset (BarNatan.Port O O')) (e : ℤ) :
    Canon.BarNatan.ComponentData (O.Loop ⊕ O'.Loop) :=
  ⟨K.image portCircle, 4 * e, 0⟩

/-- **The seamless surface, renamed, is the older one.** -/
theorem isHomeomorphic_seamless_plainSurface (C : Cobordism O O') :
    ((seamlessSurface (DottedCobordism.ofCobordism C)).toOther.relabel (plainRelabelling O)
        (plainRelabelling O')).IsHomeomorphic
      (plainSurface (S := Canon.ClarkMorrisonWalker.DisorientedSmoothing.ofCircles
          (BarNatan.otherSmoothing O).Circle)
        (T := Canon.ClarkMorrisonWalker.DisorientedSmoothing.ofCircles
          (BarNatan.otherSmoothing O').Circle)
        (Canon.ClarkMorrisonWalker.circlesCobordism (otherCob C))) := by
  set Y := seamlessSurface (DottedCobordism.ofCobordism C) with hYdef
  have : IsEmpty (Y.toOther.relabel (plainRelabelling O) (plainRelabelling O')).Seam :=
    inferInstanceAs (IsEmpty PEmpty)
  refine Canon.ClarkMorrisonWalker.DisorientedSurface.isHomeomorphic_of_flat ?_
  refine Eq.trans ?_ (Canon.ClarkMorrisonWalker.DisorientedSurface.flat_plainSurface
    (S := Canon.ClarkMorrisonWalker.DisorientedSmoothing.ofCircles
      (BarNatan.otherSmoothing O).Circle)
    (T := Canon.ClarkMorrisonWalker.DisorientedSmoothing.ofCircles
      (BarNatan.otherSmoothing O').Circle)
    (Canon.ClarkMorrisonWalker.circlesCobordism (otherCob C))).symm
  let F : Canon.BarNatan.ComponentData
      (Canon.ClarkMorrisonWalker.SurfaceAtom (circles O).toOther (circles O').toOther PEmpty) →
      Canon.BarNatan.ComponentData (O.Loop ⊕ O'.Loop) :=
    Canon.BarNatan.ComponentData.map
      (Sum.map id (Sum.elim id fun z => z.1.elim))
  let _ : Fintype Y.Region := (inferInstance : Fintype (Quotient C.rel ⊕
    (DottedCobordism.ofCobordism C).closed.ToType))
  have hatom : ∀ p : ClarkMorrisonWalker.BoundaryPiece (circles O) (circles O') PEmpty,
      Sum.map id (Sum.elim id fun z => z.1.elim) p = portCircle (piecePort p) := by
    rintro (l | l | ⟨z, i⟩)
    exacts [rfl, rfl, z.elim]
  have hopen : ∀ x, F (Y.otherRegion (Sum.inl (Quotient.mk _ x))) =
      flatPiece (C.cls x) (C.weight x) := fun x => by
    refine Canon.BarNatan.ComponentData.ext ?_ ?_ rfl
    · ext a
      simp only [F, flatPiece, Canon.BarNatan.ComponentData.map_boundary, Finset.mem_image]
      constructor
      · rintro ⟨p, hp, rfl⟩
        exact ⟨piecePort p, C.mem_cls.2 (C.rel.symm (Quotient.exact (Sum.inl_injective
          (Y.mem_otherRegion.1 hp)))), (hatom p).symm⟩
      · rintro ⟨y, hy, rfl⟩
        exact ⟨LinkHom.portPiece PEmpty y, Y.mem_otherRegion.2 (congrArg Sum.inl
          ((congrArg (Quotient.mk C.rel) (LinkHom.piecePort_portPiece y)).trans
            (Quotient.sound (C.rel.symm (C.mem_cls.1 hy))))),
          (hatom _).trans (congrArg portCircle (LinkHom.piecePort_portPiece y))⟩
    · show 4 * C.weight x - ((Y.markSides _).card : ℤ) = 4 * C.weight x
      rw [Finset.eq_empty_of_isEmpty (Y.markSides _)]
      simp
  have hclosed : ∀ c, F (Y.otherRegion (Sum.inr c)) = flatPiece ∅ (2 - 2 * (c.1.1 : ℤ)) :=
    fun c => by
    refine Canon.BarNatan.ComponentData.ext ?_ ?_ ?_
    · refine (Finset.image_eq_empty.2 (Finset.eq_empty_of_forall_notMem fun p hp => ?_)).trans
        (Finset.image_empty _).symm
      exact Sum.inl_ne_inr (Y.mem_otherRegion.1 hp)
    · show 4 * (2 - 2 * (c.1.1 : ℤ)) - ((Y.markSides _).card : ℤ) = _
      rw [Finset.eq_empty_of_isEmpty (Y.markSides _)]
      simp [flatPiece]
    · obtain ⟨g, -, hg⟩ := Multiset.mem_map.1
        (Multiset.coe_mem : c.1 ∈ C.closed.map fun g => (g, 0))
      show c.1.2 = 0
      rw [← hg]
  have hR : (Y.toOther.relabel (plainRelabelling O) (plainRelabelling O')).flat =
      (Finset.univ : Finset Y.Region).val.map fun r => F (Y.otherRegion r) := by
    refine (Multiset.map_map _ _ _).trans ((Multiset.map_map _ _ _).trans ?_)
    refine congrArg₂ Multiset.map (funext fun r => ?_)
      (congrArg (fun i => (@Finset.univ Y.Region i).val) (Subsingleton.elim _ _))
    refine (Canon.BarNatan.ComponentData.map_map _ _ _).trans
      (congrArg (fun k => Canon.BarNatan.ComponentData.map k (Y.otherRegion r)) (funext fun a => ?_))
    rcases a with a | a | ⟨z, i⟩
    exacts [rfl, rfl, z.elim]
  refine hR.trans ?_
  show ((Finset.univ : Finset (Quotient C.rel ⊕
    (DottedCobordism.ofCobordism C).closed.ToType)).val.map _) =
      ((C.otherOpen + C.otherClosed).map _).map _
  rw [Multiset.map_add, Multiset.map_add, ← Finset.univ_disjSum_univ]
  show ((Finset.univ : Finset (Quotient C.rel)).val.map Sum.inl +
    (Finset.univ : Finset (DottedCobordism.ofCobordism C).closed.ToType).val.map Sum.inr).map
      (fun r => F (Y.otherRegion r)) = _
  refine (Multiset.map_add _ _ _).trans (congrArg₂ (· + ·) ?_ ?_) <;>
    refine (Multiset.map_map _ _ _).trans ?_
  · let w : Finset (BarNatan.Port O O') → Canon.BarNatan.ComponentData (O.Loop ⊕ O'.Loop) :=
      fun K => flatPiece K (2 - 2 * ((K.sup C.genus : ℕ) : ℤ) - K.card)
    have himg : (Finset.univ : Finset (Quotient C.rel)).image (fun q => C.cls q.out) =
        Finset.univ.image C.cls := by
      ext K
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨fun ⟨q, hq⟩ => ⟨q.out, hq⟩, fun ⟨x, hx⟩ => ⟨Quotient.mk _ x,
        (C.cls_eq_of_rel (Quotient.mk_out x)).trans hx⟩⟩
    have hl : (Finset.univ : Finset (Quotient C.rel)).val.map (fun q => F (Y.otherRegion (Sum.inl q)))
        = ((Finset.univ : Finset (Quotient C.rel)).image fun q => C.cls q.out).val.map w := by
      rw [Finset.image_val_of_injOn fun q _ q' _ h => ?_, Multiset.map_map]
      · refine Multiset.map_congr rfl fun q _ => ?_
        conv_lhs => rw [← q.out_eq]
        refine (hopen q.out).trans ?_
        show _ = w (C.cls q.out)
        simp only [w, Cobordism.sup_genus_cls]
        refine congrArg (flatPiece _) ?_
        exact LinkHom.partWeight_eq _ _
      · rw [← q.out_eq, ← q'.out_eq]
        exact Quotient.sound (C.mem_cls.1 ((show C.cls q.out = C.cls q'.out from h) ▸
          C.mem_cls.2 (C.rel.refl _)))
    refine hl.trans ?_
    rw [himg]
    refine Eq.trans ?_ ((Multiset.map_map _ _ _).trans (Multiset.map_map _ _ _)).symm
    refine Multiset.map_congr rfl fun K _ => ?_
    refine Canon.BarNatan.ComponentData.ext ?_ ?_ rfl
    · show K.image portCircle = (K.image (BarNatan.portAtom O O')).image _
      rw [Finset.image_image]
      refine Finset.image_congr fun p _ => ?_
      rcases p with i | l | l
      exacts [i.elim0, rfl, rfl]
    · show 4 * _ = 4 * (2 - 2 * ((K.sup C.genus : ℕ) : ℤ) - ((K.image _).card : ℤ))
      rw [Finset.card_image_of_injective _ (BarNatan.portAtom O O').injective]
  · refine (Multiset.map_congr rfl fun c _ => hclosed c).trans ?_
    refine (Multiset.map_univ (m := (DottedCobordism.ofCobordism C).closed)
      fun c => flatPiece ∅ (2 - 2 * (c.1 : ℤ))).trans ?_
    show (C.closed.map fun g => (g, 0)).map _ = _
    refine (Multiset.map_map _ _ _).trans (Eq.trans ?_
      ((Multiset.map_map _ _ _).trans (Multiset.map_map _ _ _)).symm)
    refine Multiset.map_congr rfl fun g _ => Canon.BarNatan.ComponentData.ext ?_ ?_ rfl
    · rfl
    · show 4 * _ = 4 * (2 - 2 * (g : ℤ) - ((∅ : Finset _).card : ℤ))
      simp

variable {R : Type} [CommRing R] {ω : Rˣ}

/-- **The functor that takes seamless surfaces is the reading of the older one.** -/
theorem seamlessCob_map_eq_plainHomRead {X Y : Cob3l 0} (f : X ⟶ Y) :
    (LinkHom.seamlessCob R ω).map f = plainHomRead R ω f := by
  obtain ⟨g, rfl⟩ : ∃ g : BarNatan.Cob3.freeOf X.smoothing ⟶ BarNatan.Cob3.freeOf Y.smoothing,
      (Cob3l.quotient 0).map g = f := by
    obtain ⟨g⟩ := f
    exact ⟨g, rfl⟩
  induction g using Finsupp.induction_linear with
  | zero =>
    exact ((congrArg (LinkHom.seamlessCob R ω).map ((Cob3l.quotient 0).map_zero _ _)).trans
      (Functor.map_zero _ _ _)).trans ((congrArg (plainHomRead R ω)
        ((Cob3l.quotient 0).map_zero _ _)).trans (plainHomRead_zero _ _)).symm
  | add g h hg hh =>
    exact ((congrArg (LinkHom.seamlessCob R ω).map ((Cob3l.quotient 0).map_add)).trans
      ((LinkHom.seamlessCob R ω).map_add.trans (congrArg₂ (· + ·) hg hh))).trans
        ((congrArg (plainHomRead R ω) ((Cob3l.quotient 0).map_add)).trans
          (plainHomRead_add _ _)).symm
  | single C n =>
    have h1 : (LinkHom.seamlessCob R ω).map (Cob3l.homMk C) = plainHomRead R ω (Cob3l.homMk C) :=
      (LinkHom.seamlessCob_map_homMk R ω C).trans
        (plainHomRead_homMk C _ (isHomeomorphic_seamless_plainSurface C)).symm
    have e : (Cob3l.quotient 0).map (Finsupp.single C n :
        BarNatan.Cob3.freeOf X.smoothing ⟶ BarNatan.Cob3.freeOf Y.smoothing) =
        n • Cob3l.homMk C := by
      refine Eq.trans (congrArg (Cob3l.quotient 0).map ?_) ((Cob3l.quotient 0).map_zsmul)
      exact ((Finsupp.smul_single n C (1 : ℤ)).trans
        (congrArg _ (smul_eq_mul n 1 |>.trans (mul_one n)))).symm
    refine ((congrArg (LinkHom.seamlessCob R ω).map e).trans
      (((LinkHom.seamlessCob R ω).map_zsmul).trans (congrArg (n • ·) h1))).trans ?_
    exact ((congrArg (plainHomRead R ω) e).trans
      ((AddMonoidHom.mk' (plainHomRead R ω (X := X) (Y := Y))
        plainHomRead_add).map_zsmul n _)).symm

end Export

end
