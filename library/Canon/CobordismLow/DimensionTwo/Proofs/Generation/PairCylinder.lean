import Canon.CobordismLow.DimensionTwo.Proofs.Generation.AttachEnds
import Canon.CobordismLow.DimensionTwo.Proofs.Generation.PairShape

/-!
# The cylinder of a step of cancelling pairs

A step of pairs needs a cylinder which joins the long boxes to old data. Let a family of cells
move inside a larger class, starting at the long boxes, with its boundary and its end in the old
data, and meeting the middle class at no other time. The cylinder attached to the old data is then
local, and attached to the middle class it is local in the larger class as soon as, at each index,
two maps are weak equivalences: the old families of the new part include in it, and the starts of
the cells map onto those of the middle class.

## Main results

* `CobordismLow.Local.Sub.isLocal_cylinderBox`: the boundary with an end in the cylinder.
* `CobordismLow.Local.Sub.exists_cylinder`: the cylinder of a moving family of cells.
* `CobordismLow.Local.Sub.isWeakEquivalence_attachComparison_of_cylinder`: its comparison.
* `CobordismLow.Local.IsPairAttached.of_cylinder`: a step of pairs from a moving long box.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HigherCat

noncomputable section

namespace CobordismLow.Local.Sub

open DiagonalCylinder (start finish)

variable {N : ℕ} {T : Diagram N} (B : Sub T)

/-- A simplex at the start of a cylinder. -/
theorem app_start_mem {d : Index N} {l : SimplexCategoryᵒᵖ} (t : (T.obj d).obj l) :
    (((start T).app d).app l t).2 ∈ (SSet.stdSimplex.face ({0} : Finset (Fin 2))).obj l :=
  (SSet.stdSimplex.mem_face_iff _ _).2 fun _ ↦ Finset.mem_singleton_self _

/-- A simplex at the end of a cylinder. -/
theorem app_finish_mem {d : Index N} {l : SimplexCategoryᵒᵖ} (t : (T.obj d).obj l) :
    (((finish T).app d).app l t).2 ∈ (SSet.stdSimplex.face ({1} : Finset (Fin 2))).obj l :=
  (SSet.stdSimplex.mem_face_iff _ _).2 fun _ ↦ Finset.mem_singleton_self _

/-- A simplex of a cylinder over the end is one of the end. -/
theorem eq_app_finish {d : Index N} {l : SimplexCategoryᵒᵖ}
    (z : ((T ⋙ tensorRight Δ[1]).obj d).obj l)
    (h : z.2 ∈ (SSet.stdSimplex.face ({1} : Finset (Fin 2))).obj l) :
    z = ((finish T).app d).app l z.1 :=
  Prod.ext rfl (SSet.stdSimplex.ext _ _ fun k ↦
    Finset.mem_singleton.1 ((SSet.stdSimplex.mem_face_iff _ _).1 h k))

/-- A simplex of a cylinder over the start is one of the start. -/
theorem eq_app_start {d : Index N} {l : SimplexCategoryᵒᵖ}
    (z : ((T ⋙ tensorRight Δ[1]).obj d).obj l)
    (h : z.2 ∈ (SSet.stdSimplex.face ({0} : Finset (Fin 2))).obj l) :
    z = ((start T).app d).app l z.1 :=
  Prod.ext rfl (SSet.stdSimplex.ext _ _ fun k ↦
    Finset.mem_singleton.1 ((SSet.stdSimplex.mem_face_iff _ _).1 h k))

/-- No simplex lies over both ends. -/
theorem notMem_face_of_mem {l : SimplexCategoryᵒᵖ} {t : (Δ[1] : SSet.{0}).obj l}
    (h : t ∈ (SSet.stdSimplex.face ({0} : Finset (Fin 2))).obj l) :
    t ∉ (SSet.stdSimplex.face ({1} : Finset (Fin 2))).obj l := fun h' ↦
  absurd ((Finset.mem_singleton.1 ((SSet.stdSimplex.mem_face_iff _ _).1 h 0)).symm.trans
    (Finset.mem_singleton.1 ((SSet.stdSimplex.mem_face_iff _ _).1 h' 0))) (by decide)

/-- The boundary over the whole cylinder with the end of the cylinder. -/
abbrev cylinderBox : Sub (T ⋙ tensorRight Δ[1]) :=
  B.boxSub (SSet.stdSimplex.face ({1} : Finset (Fin 2)))

/-- The boundary over the whole cylinder with both ends of the cylinder. -/
abbrev cylinderEnds : Sub (T ⋙ tensorRight Δ[1]) :=
  B.boxSub (SSet.stdSimplex.face ({0} : Finset (Fin 2)) ⊔
    SSet.stdSimplex.face ({1} : Finset (Fin 2)))

/-- The boundary with one end lies in the boundary with both. -/
theorem cylinderBox_le : cylinderBox B ≤ cylinderEnds B :=
  fun _ _ _ h ↦ h.imp_right Or.inr

/-- **The boundary with one end.** It includes locally in the cylinder. -/
theorem isLocal_cylinderBox : IsLocal (cylinderBox B).ι := by
  let g : T ⟶ (cylinderBox B).toDiagram :=
    lift (finish T) _ fun t ↦ Or.inr (app_finish_mem t)
  have sq : IsPushout B.ι (finish B.toDiagram) g (B.boxInl _) := by
    refine isPushout_of_app rfl fun d l ↦ ?_
    have : Mono (((B.boxInl (SSet.stdSimplex.face ({1} : Finset (Fin 2)))).app d).app l) :=
      (mono_iff_injective _).2 fun x y e ↦
        Prod.ext (Subtype.ext (congrArg (fun z ↦ z.1.1) e :)) (congrArg (fun z ↦ z.1.2) e :)
    refine IsPushout.flip (Types.isPushout_of_isPullback_of_mono' ?_ ?_ fun y y' _ _ e ↦ ?_)
    · refine (Types.isPullback_iff _ _ _ _).2 ⟨rfl, fun x x' e ↦ ?_, fun z y e ↦ ?_⟩
      · exact Subtype.ext e.2
      · refine ⟨z.1, Prod.ext rfl ?_, (congrArg (fun w ↦ w.1.1) e :)⟩
        exact (congrArg (fun w ↦ w.1.2) e :).symm
    · refine Set.eq_univ_of_forall fun z ↦ ?_
      rcases z.2 with h | h
      · exact Or.inl ⟨(⟨z.1.1, h⟩, z.1.2), rfl⟩
      · exact Or.inr ⟨z.1.1, Subtype.ext (eq_app_finish z.1 h).symm⟩
    · exact congrArg (fun z ↦ z.1.1) e
  have hfin : ∀ X : Diagram N, IsLocal (finish X) := fun X ↦ isLocal_of_levelwise fun d ↦
    (HigherCat.Bridge.isWeakEquivalence_iff _).1 (Canon.isWeakEquivalence_ι (X.obj d)).2
  have : Mono (finish B.toDiagram) :=
    mono_of_mono_fac (show finish B.toDiagram ≫ DiagonalCylinder.cylinderFst _ = 𝟙 _ from rfl)
  refine (IsLocal.of_isPushout sq.flip.flip (hfin _)).of_comp_left ?_
  exact (lift_ι (finish T) (cylinderBox B) fun t ↦ Or.inr (app_finish_mem t)).symm ▸ hfin T

/-- The boundary with both ends is the cobase change of the boundary of the start. -/
theorem isPushout_cylinderEnds :
    IsPushout (lift (B.ι ≫ start T) (cylinderBox B) fun t ↦ Or.inl t.2) B.ι
      (homOfLE (cylinderBox_le B))
      (lift (start T) (cylinderEnds B) fun t ↦ Or.inr (Or.inl (app_start_mem t))) := by
  have key : ∀ (U : Sub T) (_ : U = B) (w : U.toDiagram ⟶ (cylinderBox B).toDiagram) {c : T ⟶ _},
      w ≫ (cylinderBox B).ι = U.ι ≫ start T →
      IsPushout w U.ι (homOfLE (cylinderBox_le B)) c →
      IsPushout (lift (B.ι ≫ start T) (cylinderBox B) fun t ↦ Or.inl t.2) B.ι
        (homOfLE (cylinderBox_le B)) c := by
    rintro U rfl w c hw hc
    obtain rfl : w = lift (U.ι ≫ start T) (cylinderBox U) (fun t ↦ Or.inl t.2) :=
      (cancel_mono (cylinderBox U).ι).1 (hw.trans (lift_ι _ _ _).symm)
    exact hc
  refine key (preimage (start T) (cylinderBox B))
    (Sub.ext fun t ↦ ⟨fun h ↦ Or.resolve_right h (notMem_face_of_mem (app_start_mem t)),
      fun h ↦ Or.inl h⟩) _ (lift_ι _ _ _)
    (isPushout_attach (start T) (cylinderBox_le B) (fun t ↦ Or.inr (Or.inl (app_start_mem t)))
      (fun z hz ↦ ?_) fun y y' _ _ e ↦ congrArg Prod.fst e)
  rcases hz with h | h | h
  · exact Or.inl (Or.inl h)
  · exact Or.inr ⟨z.1, (eq_app_start z h).symm⟩
  · exact Or.inl (Or.inr h)

variable {F : Diagram N} {V U W : Sub F} (hVU : V ≤ U) (hUW : U ≤ W)
  (H : T ⋙ tensorRight Δ[1] ⟶ F)
  (hW : ∀ {d : Index N} {l : SimplexCategoryᵒᵖ} (z : ((T ⋙ tensorRight Δ[1]).obj d).obj l),
    W.Mem ((H.app d).app l z))
  (hB : ∀ {d : Index N} {l : SimplexCategoryᵒᵖ} (z : ((T ⋙ tensorRight Δ[1]).obj d).obj l),
    B.Mem z.1 → V.Mem ((H.app d).app l z))
  (hfinish : ∀ {d : Index N} {l : SimplexCategoryᵒᵖ} (t : (T.obj d).obj l),
    V.Mem (((finish T ≫ H).app d).app l t))
  (hU : ∀ {d : Index N} {l : SimplexCategoryᵒᵖ} (z : ((T ⋙ tensorRight Δ[1]).obj d).obj l),
    U.Mem ((H.app d).app l z) → (cylinderEnds B).Mem z)

include hB hfinish hU in
/-- **The cylinder of a moving family of cells.** With the cells attached to the smaller
subdiagram by their starts, the cylinder from them to their ends is local over the smaller one,
and attached to the middle one it is local in the larger one when the comparison is a weak
equivalence at each index. -/
theorem exists_cylinder {P : Diagram N} {v : B.toDiagram ⟶ V.toDiagram} {a : V.toDiagram ⟶ P}
    {c : T ⟶ P} (sq : IsPushout v B.ι a c) (q : P ⟶ U.toDiagram) (ha : a ≫ q = homOfLE hVU)
    (hc : c ≫ q ≫ U.ι = start T ≫ H)
    (hcomp : ∀ d, Canon.IsWeakEquivalence ((attachComparison H hUW hW).app d)) :
    ∃ (R Y' : Diagram N) (j : P ⟶ R) (c' : U.toDiagram ⟶ Y') (d : R ⟶ Y') (f : Y' ⟶ W.toDiagram),
      Mono j ∧ Mono (a ≫ j) ∧ IsLocal (a ≫ j) ∧ IsPushout q j c' d ∧ IsLocal f ∧
        Mono ((a ≫ j) ≫ d) ∧ ((a ≫ j) ≫ d) ≫ f = homOfLE (hVU.trans hUW) := by
  have hv : v ≫ V.ι = B.ι ≫ start T ≫ H := by
    rw [← hc, ← Category.assoc B.ι, ← sq.w, Category.assoc, reassoc_of% ha, homOfLE_ι]
  have hbox : ∀ {d : Index N} {l : SimplexCategoryᵒᵖ} (z : ((cylinderBox B).toDiagram.obj d).obj l),
      V.Mem ((((cylinderBox B).ι ≫ H).app d).app l z) := fun {d l} z ↦ z.2.elim (hB z.1) fun h ↦ by
    have := hfinish z.1.1
    rwa [show ((finish T ≫ H).app d).app l z.1.1 = (H.app d).app l z.1 from
      congrArg ((H.app d).app l) (eq_app_finish z.1 h).symm] at this
  -- the cylinder over the smaller subdiagram
  let r := lift ((cylinderBox B).ι ≫ H) V hbox
  have hr : (lift (B.ι ≫ start T) (cylinderBox B) fun t ↦ Or.inl t.2) ≫ r = v :=
    (cancel_mono V.ι).1 hv.symm
  have sqE := isPushout_cylinderEnds B
  let u : (cylinderEnds B).toDiagram ⟶ P := sqE.desc (r ≫ a) c (by rw [← sq.w, ← hr]; rfl)
  have hu₀ : homOfLE (cylinderBox_le B) ≫ u = r ≫ a := sqE.inl_desc _ _ _
  have hu₁ : _ ≫ u = c := sqE.inr_desc _ _ _
  have sqP : IsPushout r (homOfLE (cylinderBox_le B)) a u :=
    IsPushout.of_left (hu₁.symm ▸ hr.symm ▸ sq) hu₀.symm sqE
  have hR : IsPushout u (cylinderEnds B).ι (pushout.inl u (cylinderEnds B).ι)
      (pushout.inr u (cylinderEnds B).ι) := IsPushout.of_hasPushout _ _
  let j := pushout.inl u (cylinderEnds B).ι
  have : Mono j := Adhesive.mono_of_isPushout_of_mono_right hR
  have hk : IsLocal (a ≫ j) :=
    IsLocal.of_isPushout (sqP.paste_vert hR) (homOfLE_ι (cylinderBox_le B) ▸ isLocal_cylinderBox B)
  have : Mono (a ≫ j) := by
    have : Mono a := Adhesive.mono_of_isPushout_of_mono_right sq
    exact mono_comp _ _
  -- the cylinder over the middle subdiagram
  have hq : u ≫ q ≫ U.ι = (cylinderEnds B).ι ≫ H := by
    refine sqE.hom_ext ?_ ?_
    · rw [reassoc_of% hu₀, reassoc_of% ha, homOfLE_ι, reassoc_of% (homOfLE_ι (cylinderBox_le B))]
      exact lift_ι _ _ hbox
    · rw [reassoc_of% hu₁, hc]
      rfl
  have hY : IsPushout q j (pushout.inl q j) (pushout.inr q j) := IsPushout.of_hasPushout _ _
  have hends : preimage H U = cylinderEnds B := Sub.ext fun z ↦ ⟨hU z, fun hz ↦ by
    have h := (((u ≫ q).app _).app _ ⟨z, hz⟩).2
    have e := ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app hq _) _) ⟨z, hz⟩
    change U.Mem _
    rw [← show _ = (H.app _).app _ z from e]
    exact h⟩
  have key : ∀ (E : Sub (T ⋙ tensorRight Δ[1])) (_ : E = cylinderEnds B)
      (t : E.toDiagram ⟶ U.toDiagram), t ≫ U.ι = E.ι ≫ H →
      IsPushout t E.ι (pushout.inl q j) (pushout.inr u (cylinderEnds B).ι ≫ pushout.inr q j) := by
    rintro E rfl t ht
    rw [show t = u ≫ q from (cancel_mono U.ι).1 (ht.trans (by rw [Category.assoc, hq]))]
    exact hR.paste_horiz hY
  have sqY := key _ hends (lift ((preimage H U).ι ≫ H) U fun z ↦ z.2) (lift_ι _ _ _)
  let f := sqY.isoPushout.hom ≫ attachComparison H hUW hW
  have hf : IsLocal f := (isLocal_of_isIso _).comp
    (isLocal_of_levelwise fun d ↦ (HigherCat.Bridge.isWeakEquivalence_iff _).1 (hcomp d))
  have : Mono (pushout.inl q j) := Adhesive.mono_of_isPushout_of_mono_right hY
  have e : (a ≫ j) ≫ pushout.inr q j = homOfLE hVU ≫ pushout.inl q j := by
    rw [Category.assoc, ← hY.w, reassoc_of% ha]
  have : Mono ((a ≫ j) ≫ pushout.inr q j) := e ▸ mono_comp _ _
  refine ⟨_, _, j, pushout.inl q j, pushout.inr q j, f, inferInstance, inferInstance, hk, hY, hf,
    inferInstance, ?_⟩
  rw [e, Category.assoc, ← Category.assoc (pushout.inl q j), IsPushout.inl_isoPushout_hom]
  exact (congrArg (homOfLE hVU ≫ ·) (pushout.inl_desc (homOfLE hUW) _ _)).trans
    (homOfLE_comp hVU hUW)

include hB hfinish hU in
/-- The families in the middle subdiagram over the new part are the starts of the cylinders. -/
theorem isWeakEquivalence_fromPreimage_start (d : Index N) {Z E : (F.obj d).Subcomplex}
    (hEmem : ∀ {l : SimplexCategoryᵒᵖ} (z : (F.obj d).obj l),
      z ∈ E.obj l ↔ z ∈ Z.obj l ∧ U.Mem z ∧ ¬ V.Mem z)
    (hE : Canon.IsWeakEquivalence
      (CategoryTheory.Subfunctor.fromPreimage E ((start T ≫ H).app d))) :
    Canon.IsWeakEquivalence (CategoryTheory.Subfunctor.fromPreimage E (H.app d)) := by
  let f := H.app d
  let e₀ : (E.preimage ((start T ≫ H).app d) : SSet.{0}) ⟶
      (E.preimage f : SSet.{0}) :=
    SSet.Subcomplex.lift ((E.preimage ((start T ≫ H).app d)).ι ≫
      (start T).app d) (by
      rintro l _ ⟨t, rfl⟩
      exact t.2)
  have : IsIso e₀ := (NatTrans.isIso_iff_isIso_app _).2 fun l ↦ (isIso_iff_bijective _).2
    ⟨fun x y h ↦ Subtype.ext (congrArg (fun z ↦ z.1.1) h :), fun z ↦ by
      rcases hU z.1 ((hEmem _).1 z.2).2.1 with h | h | h
      · exact absurd (hB _ h) ((hEmem _).1 z.2).2.2
      · refine ⟨⟨z.1.1, ?_⟩, Subtype.ext (eq_app_start z.1 h).symm⟩
        exact (congrArg (fun x ↦ f.app l x ∈ E.obj l)
          (eq_app_start z.1 h)).mp z.2
      · exact absurd ((eq_app_finish z.1 h).symm ▸ hfinish z.1.1) ((hEmem _).1 z.2).2.2⟩
  exact (Canon.IsWeakEquivalence.comp_iff_right (Canon.IsWeakEquivalence.of_isIso e₀)).1 hE

include hVU hB hfinish hU in
/-- The old families of the new part of the cylinders include in it by a weak equivalence: off
the boundary the new part is a cylinder. -/
theorem isWeakEquivalence_preimage_off
    (hBmap : ∀ {d : Index N} {l l' : SimplexCategoryᵒᵖ} (f : l ⟶ l') (t : (T.obj d).obj l),
      B.Mem ((T.obj d).map f t) → B.Mem t)
    (hstart : ∀ {d : Index N} {l : SimplexCategoryᵒᵖ} (t : (T.obj d).obj l),
      V.Mem (((start T ≫ H).app d).app l t) → B.Mem t)
    (d : Index N) {Z : (F.obj d).Subcomplex}
    (hcell : ∀ {l : SimplexCategoryᵒᵖ} (z : ((T ⋙ tensorRight Δ[1]).obj d).obj l),
      ¬ B.Mem z.1 → (H.app d).app l z ∈ Z.obj l) :
    Canon.IsWeakEquivalence (SSet.Subcomplex.homOfLE
      (show (Z ⊓ V.set d).preimage (H.app d) ≤ Z.preimage (H.app d) from fun _ _ h ↦ h.1)) := by
  let f := H.app d
  -- the part off the boundary is a cylinder
  let O : (T.obj d).Subcomplex :=
    { obj := fun _ ↦ {t | ¬ B.Mem t}
      map := fun g t ht h ↦ ht (hBmap g t h) }
  let Off : ((T ⋙ tensorRight Δ[1]).obj d).Subcomplex :=
    { obj := fun _ ↦ {z | ¬ B.Mem z.1}
      map := fun g z hz h ↦ hz (hBmap g z.1 h) }
  let Off₁ := Off ⊓ (cylinderBox B).set d
  have hmem : ∀ {l : SimplexCategoryᵒᵖ} (z : ((T ⋙ tensorRight Δ[1]).obj d).obj l),
      f.app l z ∈ (Z ⊓ V.set d).obj l ↔ f.app l z ∈ Z.obj l ∧ (cylinderBox B).Mem z := by
    refine fun z ↦ and_congr_right fun _ ↦ ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
    · rcases hU z (hVU _ hz) with h | h | h
      · exact Or.inl h
      · refine Or.inl (hstart z.1 ?_)
        rwa [show ((start T ≫ H).app d).app _ z.1 = f.app _ z from
          congrArg (f.app _) (eq_app_start z h).symm]
      · exact Or.inr h
    · rcases hz with h | h
      · exact hB z h
      · exact (eq_app_finish z h).symm ▸ hfinish z.1
  have hinf : (Z ⊓ V.set d).preimage f ⊓ Off = Off₁ := Subfunctor.ext (funext fun l ↦
    Set.ext fun z ↦ ⟨fun h ↦ ⟨h.2, ((hmem z).1 h.1).2⟩,
      fun h ↦ ⟨(hmem z).2 ⟨hcell z h.1, h.2⟩, h.1⟩⟩)
  have hsup : (Z ⊓ V.set d).preimage f ⊔ Off = Z.preimage f := by
    refine le_antisymm (sup_le (fun _ z h ↦ h.1) fun _ z h ↦ hcell z h) fun l z h ↦ ?_
    exact (em (B.Mem z.1)).imp (fun hz ↦ (hmem z).2 ⟨h, Or.inl hz⟩) id
  have sqA : IsPushout (SSet.Subcomplex.homOfLE (show Off₁ ≤ (Z ⊓ V.set d).preimage f from
        hinf ▸ inf_le_left))
      (SSet.Subcomplex.homOfLE (show Off₁ ≤ Off from inf_le_left))
      (SSet.Subcomplex.homOfLE (show (Z ⊓ V.set d).preimage f ≤ Z.preimage f from
        fun _ z h ↦ h.1))
      (SSet.Subcomplex.homOfLE (show Off ≤ Z.preimage f from hsup ▸ le_sup_right)) :=
    SSet.Subcomplex.BicartSq.isPushout ⟨hsup, hinf⟩
  let e₁ : (O : SSet.{0}) ⟶ (Off₁ : SSet.{0}) :=
    SSet.Subcomplex.lift (O.ι ≫ (finish T).app d) (by
      rintro l _ ⟨t, rfl⟩
      exact ⟨t.2, Or.inr (app_finish_mem t.1)⟩)
  let e : (O : SSet.{0}) ⊗ Δ[1] ⟶ (Off : SSet.{0}) :=
    SSet.Subcomplex.lift (O.ι ▷ Δ[1]) (by
      rintro l _ ⟨z, rfl⟩
      exact z.1.2)
  have : IsIso e₁ := (NatTrans.isIso_iff_isIso_app _).2 fun l ↦ (isIso_iff_bijective _).2
    ⟨fun x y h ↦ Subtype.ext (congrArg (fun z ↦ z.1.1) h :), fun z ↦
      ⟨⟨z.1.1, z.2.1⟩, Subtype.ext (eq_app_finish z.1 (z.2.2.resolve_left z.2.1)).symm⟩⟩
  have : IsIso e := (NatTrans.isIso_iff_isIso_app _).2 fun l ↦ (isIso_iff_bijective _).2
    ⟨fun x y h ↦ Prod.ext (Subtype.ext (congrArg (fun z ↦ z.1.1) h :))
        (congrArg (fun z ↦ z.1.2) h :), fun z ↦ ⟨(⟨z.1.1, z.2⟩, z.1.2), rfl⟩⟩
  refine Canon.IsWeakEquivalence.of_isPushout sqA ?_
  refine (Canon.IsWeakEquivalence.comp_iff_right (Canon.IsWeakEquivalence.of_isIso e₁)).1 ?_
  rw [show e₁ ≫ SSet.Subcomplex.homOfLE (show Off₁ ≤ Off from inf_le_left) = SSet.ι₁ ≫ e from
    rfl]
  exact (Canon.isWeakEquivalence_ι _).2.comp (.of_isIso e)

include hVU hB hfinish hU in
/-- **The comparison of a cylinder.** At an index let the new families of the larger subdiagram
form a part whose old families include in it by a weak equivalence, and whose families in the
middle subdiagram correspond to the starts of the cells by one. Then the comparison is a weak
equivalence there. -/
theorem isWeakEquivalence_attachComparison_of_cylinder
    (hBmap : ∀ {d : Index N} {l l' : SimplexCategoryᵒᵖ} (f : l ⟶ l') (t : (T.obj d).obj l),
      B.Mem ((T.obj d).map f t) → B.Mem t)
    (hstart : ∀ {d : Index N} {l : SimplexCategoryᵒᵖ} (t : (T.obj d).obj l),
      V.Mem (((start T ≫ H).app d).app l t) → B.Mem t)
    (d : Index N) {Z E : (F.obj d).Subcomplex} (hcov : Z ⊔ U.set d = W.set d)
    (hEmem : ∀ {l : SimplexCategoryᵒᵖ} (z : (F.obj d).obj l),
      z ∈ E.obj l ↔ z ∈ Z.obj l ∧ U.Mem z ∧ ¬ V.Mem z)
    (hcell : ∀ {l : SimplexCategoryᵒᵖ} (z : ((T ⋙ tensorRight Δ[1]).obj d).obj l),
      ¬ B.Mem z.1 → (H.app d).app l z ∈ Z.obj l)
    (hA : Canon.IsWeakEquivalence
      (SSet.Subcomplex.homOfLE (show Z ⊓ V.set d ≤ Z from inf_le_left)))
    (hE : Canon.IsWeakEquivalence
      (CategoryTheory.Subfunctor.fromPreimage E ((start T ≫ H).app d))) :
    Canon.IsWeakEquivalence ((attachComparison H hUW hW).app d) := by
  refine isWeakEquivalence_attachComparison_of_twoEnds H hUW hW d
    (A := Z ⊓ V.set d) (E := E) (Z := Z)
    (le_antisymm (fun _ z hz ↦ (((hEmem z).1 hz.2).2.2 hz.1.2).elim) bot_le)
    (le_antisymm (sup_le (inf_le_inf_left _ fun _ z hz ↦ hVU z hz)
      fun _ z hz ↦ ⟨((hEmem z).1 hz).1, ((hEmem z).1 hz).2.1⟩)
      fun _ z hz ↦ (em (V.Mem z)).imp (⟨hz.1, ·⟩) fun h ↦ (hEmem z).2 ⟨hz.1, hz.2, h⟩)
    hcov (fun z ↦ (em (B.Mem z.1)).elim (fun h ↦ Or.inr (hVU _ (hB z h)))
      fun h ↦ Or.inl (hcell z h)) hA
    (isWeakEquivalence_preimage_off B hVU H hB hfinish hU hBmap hstart d hcell)
    (isWeakEquivalence_fromPreimage_start B H hB hfinish hU d hEmem hE)

end CobordismLow.Local.Sub

namespace CobordismLow.Local

open DiagonalCylinder (start finish)

variable {F : Diagram 2} {V U W : Sub F} {S : SSet.{0}}

/-- **A step of pairs from a moving long box.** Let the upper left boxes of given configurations
be attached to the old data to reach the middle class up to a local map, and let the long
boxes move in the larger class to old data, with old boundary and meeting the middle class only at
their ends. When the comparison of this cylinder is a weak equivalence at each index, the
configurations make a step of pairs. -/
theorem IsPairAttached.of_cylinder
    {w : (part pairOld).toDiagram ⋙ tensorRight S ⟶ V.toDiagram} (hVU : V ≤ U) (hUW : U ≤ W)
    (C : (part pairRegion).toDiagram ⋙ tensorRight S ⟶ U.toDiagram)
    (hC : Functor.whiskerRight (Sub.homOfLE (part_mono (pairOld_le.trans pairCell_le)))
      (tensorRight S) ≫ C = w ≫ Sub.homOfLE hVU)
    {cb : corep (Index.mk 1 unitIndex) ⟶ (part pairCell).toDiagram}
    (hcb : cb ≫ (part pairCell).ι = upperLeftBox)
    (φ : corep (Index.mk 1 unitIndex) ⋙ tensorRight S ⟶ F)
    (hφC : φ = Functor.whiskerRight cb (tensorRight S) ≫
      Functor.whiskerRight (Sub.homOfLE (part_mono pairCell_le)) (tensorRight S) ≫ C ≫ U.ι)
    (hattach : ∃ (P : Diagram 2) (w₀ : (part (boundary 1 unitIndex)).toDiagram ⋙ tensorRight S ⟶
        V.toDiagram) (a : V.toDiagram ⟶ P)
      (c : corep (Index.mk 1 unitIndex) ⋙ tensorRight S ⟶ P) (e : P ⟶ U.toDiagram),
      IsPushout w₀ (Functor.whiskerRight (part (boundary 1 unitIndex)).ι (tensorRight S)) a c ∧
        IsLocal e ∧ a ≫ e = Sub.homOfLE hVU ∧ c ≫ e ≫ U.ι = φ)
    {cl : corep (Index.mk 1 unitIndex) ⟶ (part pairLong).toDiagram}
    (hcl : cl ≫ (part pairLong).ι = longBox)
    (H : (corep (Index.mk 1 unitIndex) ⋙ tensorRight S) ⋙ tensorRight Δ[1] ⟶ F)
    (hstart : start _ ≫ H = Functor.whiskerRight cl (tensorRight S) ≫
      Functor.whiskerRight (Sub.homOfLE (part_mono pairLong_le)) (tensorRight S) ≫ C ≫ U.ι)
    (hW : ∀ {d : Index 2} {l : SimplexCategoryᵒᵖ}
      (z : (((corep (Index.mk 1 unitIndex) ⋙ tensorRight S) ⋙ tensorRight Δ[1]).obj d).obj l),
      W.Mem ((H.app d).app l z))
    (hbd : ∀ {d : Index 2} {l : SimplexCategoryᵒᵖ}
      (z : (((corep (Index.mk 1 unitIndex) ⋙ tensorRight S) ⋙ tensorRight Δ[1]).obj d).obj l),
      (part (boundary 1 unitIndex)).Mem z.1.1 → V.Mem ((H.app d).app l z))
    (hfinish : ∀ {d : Index 2} {l : SimplexCategoryᵒᵖ}
      (t : ((corep (Index.mk 1 unitIndex) ⋙ tensorRight S).obj d).obj l),
      V.Mem (((finish _ ≫ H).app d).app l t))
    (hU : ∀ {d : Index 2} {l : SimplexCategoryᵒᵖ}
      (z : (((corep (Index.mk 1 unitIndex) ⋙ tensorRight S) ⋙ tensorRight Δ[1]).obj d).obj l),
      U.Mem ((H.app d).app l z) →
        (Sub.cylinderEnds ((part (boundary 1 unitIndex)).boxSub (⊥ : S.Subcomplex))).Mem z)
    (hcomp : ∀ d, Canon.IsWeakEquivalence ((Sub.attachComparison H hUW hW).app d)) :
    IsPairAttached w
      (Functor.whiskerRight (Sub.homOfLE (part_mono pairOld_le_long)) (tensorRight S))
      (Functor.whiskerRight (Sub.homOfLE (part_mono pairLong_le)) (tensorRight S))
      (Sub.homOfLE (hVU.trans hUW)) := by
  refine IsPairAttached.of_attached hVU C hC hcb φ hφC hattach
    fun {P a w'} sq q ha hq ↦ ?_
  obtain ⟨wl, cl', hwl, hcl', hlong⟩ := exists_isPushout_pairLong
  obtain rfl : cl = cl' := (cancel_mono (part pairLong).ι).1 (hcl.trans hcl'.symm)
  let B := (part (boundary 1 unitIndex)).boxSub (⊥ : S.Subcomplex)
  let e := (part (boundary 1 unitIndex)).boxInl (⊥ : S.Subcomplex)
  have : IsIso e := isIso_of_bijective _ fun d l ↦
    ⟨fun x y h ↦ Prod.ext (Subtype.ext (congrArg (fun z ↦ z.1.1) h :))
        (congrArg (fun z ↦ z.1.2) h :),
      fun z ↦ ⟨(⟨z.1.1, z.2.resolve_right id⟩, z.1.2), rfl⟩⟩
  have sqB : IsPushout (inv e ≫ Functor.whiskerRight wl (tensorRight S) ≫ w) B.ι a
      (Functor.whiskerRight cl (tensorRight S) ≫ w') :=
    ((isPushout_whiskerRight hlong S).paste_horiz sq).of_iso (asIso e) (Iso.refl _) (Iso.refl _)
      (Iso.refl _) (by simp) (by simp; rfl) (by simp) (by simp)
  refine Sub.exists_cylinder B hVU hUW H hW (fun z h ↦ hbd z (h.resolve_right id)) hfinish hU sqB
    q ha ?_ hcomp
  rw [hstart, Category.assoc, reassoc_of% hq]

end CobordismLow.Local
