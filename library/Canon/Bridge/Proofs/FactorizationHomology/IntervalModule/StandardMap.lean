/-
The map of coherent data made to have the standard readings of a collar as values.
-/
import Canon.Bridge.Proofs.FactorizationHomology.IntervalModule.StandardSet
import Canon.Bridge.Proofs.FactorizationHomology.IntervalModule.Action

/-!
# Attachments of discs in the standard gauge

* `standardGauge`, `standardMap`: the gauge of the standard readings of a collar and the map of
  the replaced data on the oriented surfaces.
* `sendsAttachmentsTo_standardMap`: the map sends the attachments along the collar to the action
  that they give.
-/

universe w

open CategoryTheory MonoidalCategory Simplicial Opposite InfinityCat OperadicNerve

noncomputable section

namespace FactorizationHomology.Bridge

open PrTensor PrTensor.PrOp.Fam

/-- A constant class and its casts around a class of paths. -/
theorem cast_trans_refl_cast {X Y : SurfFam.{w}} {a a' b b' : X ⟶ Y}
    (p : Path.Homotopic.Quotient a b) (e : a' = a) (e' : b' = b) :
    (p.cast e e').trans ((Path.Homotopic.Quotient.refl b).cast e' rfl) =
      ((Path.Homotopic.Quotient.refl a).cast e rfl).trans p := by
  subst e e'
  simp

/-- The simplex of a path with cast ends. -/
theorem homotopy_cast {X Y : SurfFam.{w}} {e h e' h' : X ⟶ Y} (γ : Path e h) (a : e' = e)
    (b : h' = h) : OperadicNerve.homotopy γ = OperadicNerve.homotopy (γ.cast a b) := by
  subst a b
  rfl

namespace FamPseudo

variable {k : Type w} [CommRing k] {P : Surface.{w + 1} false → Prop}
  {V : FamPseudo k (Surface.forget.{w + 1} false) (Surface.continuous_comp.{w + 1} false) P}

section At

variable (W : V.Gauge) {K : SSet.{w + 2}}
  (j : K ⟶ OperadicNerve (Surface.forget.{w + 1} false) (Surface.continuous_comp.{w + 1} false))
  (hj : ∀ (v : K _⦋0⦌) (l : Fin (OperadicNerve.family (j.app _ v)).1),
    P ((OperadicNerve.family (j.app _ v)).2 l))

theorem Gauge.readingAt_hom_eq (F G : V.Frame) (f : F.fam.1 ⟶ G.fam.1) :
    W.readingAt F G (W.readingAt F G f).hom = W.readingAt F G f :=
  congrArg (W.readingAt F G) (W.hom_readingAt F G f)

/-- The map at a triangle, the third morphism read by the gauge. -/
theorem Gauge.toMap_triangle_at (σ : K _⦋2⦌) {F G H : V.Frame} {r : F ⟶ G} {s : G ⟶ H}
    (hr : W.readingAt F G r.hom = r) (hs : W.readingAt G H s.hom = s) {f : F.fam.1 ⟶ H.fam.1}
    (γ : Path f (r.hom ≫ s.hom)) (hσ : j.app _ σ = OperadicNerve.triangle r.hom s.hom γ) :
    ((strictify W).toMap j hj).app (op ⦋2⦌) σ =
      PrOp.triangle r.read s.read (h := (W.readingAt F H f).read)
        (Reading.cell (W.readingAt F H f) (r ≫ s)
          ((Path.Homotopic.Quotient.mk γ).cast (W.hom_readingAt F H f) rfl)) := by
  have e : ∀ {f' : F.fam.1 ⟶ H.fam.1} (h : f' = f),
      OperadicNerve.triangle r.hom s.hom γ =
        OperadicNerve.triangle r.hom s.hom (γ.cast h rfl) := by
    intro f' h
    subst h
    rfl
  exact W.toMap_triangle j hj σ r s (W.readingAt F H f) hr hs (W.readingAt_hom_eq F H f)
    (γ.cast (W.hom_readingAt F H f) rfl) (hσ.trans (e (W.hom_readingAt F H f)))

/-- The map at a homotopy, the morphisms read by the gauge. -/
theorem Gauge.toMap_homotopy_at (σ : K _⦋2⦌) {F G : V.Frame} {e h : F.fam.1 ⟶ G.fam.1}
    (γ : Path e h) (hσ : j.app _ σ = OperadicNerve.homotopy γ) :
    ((strictify W).toMap j hj).app (op ⦋2⦌) σ =
      PrOp.homotopy (Reading.cell (W.readingAt F G e) (W.readingAt F G h)
        ((Path.Homotopic.Quotient.mk γ).cast (W.hom_readingAt F G e)
          (W.hom_readingAt F G h))) := by
  exact W.toMap_homotopy j hj σ (W.readingAt F G e) (W.readingAt F G h)
    (W.readingAt_hom_eq F G e) (W.readingAt_hom_eq F G h)
    (γ.cast (W.hom_readingAt F G e) (W.hom_readingAt F G h))
    (hσ.trans (homotopy_cast γ (W.hom_readingAt F G e) (W.hom_readingAt F G h)))

end At

variable {A M : Pr.{w, w, w+1} k} [MonoidalCategory A.carrier] (Γ : V.PlaneMul A) (ι : V.InertIso)
  {S : Surface.{w + 1} false} (hM : V.HasValue S M) {c : Surface.plane.{w + 1} false ⟶ S}
  (hc : Surface.IsProperAtEnd c)

/-- The gauge of the standard readings of a collar. -/
def standardGauge : V.Gauge :=
  Gauge.ofReadings (standardSet ι Γ hM hc) (isCoherent_standardSet ι Γ hM hc)

theorem standardGauge_reads (t : StandardTag) {F G : V.Frame} (r : F ⟶ G)
    (hr : standardReading ι Γ hM hc t = Reading.item r) :
    (standardGauge Γ ι hM hc).readingAt F G r.hom = r :=
  Gauge.readingAt_ofReadings _ r (Or.inl ⟨t, hr⟩)

variable (hP : ∀ T, P T)

/-- The map of the data with the standard readings of a collar as values. -/
def standardMap : (Mfld2Op.{w + 1} false).1 ⟶ PrOp.{w} k :=
  (strictify (standardGauge Γ ι hM hc)).toMap (𝟙 _) fun _ _ => hP _

theorem standardMap_mulForget :
    (standardMap Γ ι hM hc hP).app (op ⦋2⦌)
        (OperadicNerve.triangle (Mfld2Op.attachMulHom S)
          (OperadicNerve.Fam.memberHom (Mfld2Op.withDisk S) 1) (Path.refl _)) =
      PrOp.triangle (attachMul Γ ι hM).read (member ι Γ hM).read
        (h := (attachMul Γ ι hM).read ≫ (member ι Γ hM).read) (𝟙 _) :=
  ((standardGauge Γ ι hM hc).toMap_triangle (𝟙 _) (fun _ _ => hP _) _ (attachMul Γ ι hM)
    (member ι Γ hM) (attachMul Γ ι hM ≫ member ι Γ hM)
    (standardGauge_reads Γ ι hM hc .attachMul _ rfl) (standardGauge_reads Γ ι hM hc .member _ rfl)
    (standardGauge_reads Γ ι hM hc .beside _ rfl) (Path.refl _) rfl).trans
    (congrArg (fun a => PrOp.triangle (attachMul Γ ι hM).read (member ι Γ hM).read a)
      (Reading.cell_refl (attachMul Γ ι hM ≫ member ι Γ hM)))

theorem standardMap_forgetMul :
    (standardMap Γ ι hM hc hP).app (op ⦋2⦌)
        (OperadicNerve.triangle (Mfld2Op.forgetFirstHom S) Disk2Op.mulMap.toHom (Path.refl _)) =
      PrOp.triangle (forget ι Γ hM).read Γ.mul.read
        (h := (forget ι Γ hM).read ≫ Γ.mul.read) (𝟙 _) := by
  have ht := standardGauge_reads Γ ι hM hc .beside (attachMul Γ ι hM ≫ member ι Γ hM) rfl
  rw [attachMul_comp_member] at ht
  exact ((standardGauge Γ ι hM hc).toMap_triangle (𝟙 _) (fun _ _ => hP _) _ (forget ι Γ hM)
    Γ.mul (forget ι Γ hM ≫ Γ.mul) (standardGauge_reads Γ ι hM hc .forget _ rfl)
    (standardGauge_reads Γ ι hM hc .mul _ rfl) ht (Path.refl _) rfl).trans
    (congrArg (fun a => PrOp.triangle (forget ι Γ hM).read Γ.mul.read a)
      (Reading.cell_refl (forget ι Γ hM ≫ Γ.mul)))

/-- In the standard gauge two discs beside the surface multiply as discs do. -/
theorem sendsMulBesideTo_standardMap :
    SendsMulBesideTo (standardMap Γ ι hM hc hP) A M S :=
  ⟨Γ.cocont, standardMap_mulForget Γ ι hM hc hP, standardMap_forgetMul Γ ι hM hc hP⟩

/-- In the standard gauge the attachments along the collar are the action that they give. -/
theorem sendsAttachmentsTo_standardMap (hΓ : Γ.IsAlgebra ι) :
    letI := intervalAction Γ ι hM hc hΓ
    SendsAttachmentsTo (standardMap Γ ι hM hc hP) c A M := by
  let _ := intervalAction Γ ι hM hc hΓ
  let W := standardGauge Γ ι hM hc
  have hattach := standardGauge_reads Γ ι hM hc .attach (attach Γ hM hc) rfl
  have hL : (W.readingAt (Frame.one hM) (Frame.one hM) (𝟙 _)) = 𝟙 (Frame.one hM) :=
    W.readingAt_id _
  have hassoc : assocCell Γ ι hM hc =
      actionAssocCell A M Γ.cocont (cocontinuous_actFunctor Γ hM hc) :=
    cell_ext fun x => funext fun i => by
      obtain rfl : i = (0 : Fin 1) := Subsingleton.elim _ _
      obtain ⟨⟨m, a, b⟩, rfl⟩ : ∃ q : M.carrier × A.carrier × A.carrier,
          point₃ q.1 q.2.1 q.2.2 = x :=
        ⟨(x (0 : Fin 3), x (1 : Fin 3), x (2 : Fin 3)), funext fun i => by fin_cases i <;> rfl⟩
      rfl
  have hunit : unitCell Γ ι hM hc =
      Groupoid.inv (actionUnitCell A M (cocontinuous_actFunctor Γ hM hc)) := by
    refine (cancel_epi (actionUnitCell A M (cocontinuous_actFunctor Γ hM hc))).1
      (Eq.trans ?_ (Groupoid.comp_inv _).symm)
    refine cell_ext fun x => funext fun i => ?_
    obtain rfl : i = (0 : Fin 1) := Subsingleton.elim _ _
    have hx : x = point₁ (hM := hM) (x (0 : Fin 1)) := funext fun i => by fin_cases i; rfl
    rw [hx, cellApp_comp]
    exact (actUnit Γ ι hM hc (x (0 : Fin 1))).hom_inv_id
  refine ⟨hc, ⟨Γ.cocont, cocontinuous_actFunctor Γ hM hc,
    ⟨_, _, W.toMap_triangle_at (𝟙 _) (fun _ _ => hP _) _ (r := attachMul Γ ι hM)
        (s := attach Γ hM hc) (standardGauge_reads Γ ι hM hc .attachMul _ rfl) hattach
        (Path.refl _) rfl,
      _, _, _, W.toMap_triangle_at (𝟙 _) (fun _ _ => hP _) _ (r := attachLeft Γ ι hM hc)
        (s := attach Γ hM hc) (standardGauge_reads Γ ι hM hc .attachLeft _ rfl) hattach
        (Path.refl _) rfl,
      W.toMap_homotopy_at (𝟙 _) (fun _ _ => hP _) _ (F := threeMembers Γ hM)
        (G := Frame.one hM) (Mfld2Op.attachAssocPath c hc) rfl, ?_⟩,
    ?_⟩, sendsMulBesideTo_standardMap Γ ι hM hc hP⟩
  · refine (Reading.cell_trans _ _ _ _ _).symm.trans ?_
    refine Eq.trans ?_ (congrArg (_ ≫ ·) hassoc)
    refine Eq.trans ?_ (Reading.cell_trans _ (mulThenAttach Γ ι hM hc) _ _ _)
    exact congrArg (Reading.cell _ _) (cast_trans_refl_cast _ _ _)
  · refine ⟨_, _, _, W.toMap_triangle_at (𝟙 _) (fun _ _ => hP _) _ (r := attachUnit Γ ι hM)
      (s := attach Γ hM hc) (standardGauge_reads Γ ι hM hc .attachUnit _ rfl) hattach
      (Path.refl _) rfl,
      W.toMap_homotopy (𝟙 _) (fun _ _ => hP _) _ (𝟙 (Frame.one hM)) (W.readingAt _ _ _) hL
        (W.readingAt_hom_eq _ _ _)
        ((Mfld2Op.attachUnitPath c hc).cast rfl (W.hom_readingAt _ _ _))
        (homotopy_cast _ rfl _), ?_⟩
    refine (Reading.cell_trans _ _ _ _ _).symm.trans (Eq.trans ?_ hunit)
    exact congrArg (Reading.cell _ _) ((cast_trans_refl_cast
      (Path.Homotopic.Quotient.mk (Mfld2Op.attachUnitPath c hc)) rfl _).trans
        (Path.Homotopic.Quotient.refl_trans _))

end FamPseudo

end FactorizationHomology.Bridge

end
