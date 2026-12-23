/-
The components of the isomorphisms of isotopies that move one member of a surface with discs.
-/
import Canon.Bridge.Proofs.FactorizationHomology.IntervalModule.UnitCells

/-!
# Components of the cells beside a surface

The value at an isotopy that moves one member of a surface with discs is, at that member, the
value at the isotopy of the member, and at the other member the identity: `mulBesideCell` gives
the associator, `halfFirstCell` and `halfSecondCell` the inverse unitors, `attachBesideCell` and
`squeezeCell` the cells of associativity and unit of the attachment.
-/

universe w

open CategoryTheory MonoidalCategory InfinityCat OperadicNerve unitInterval

noncomputable section

namespace FactorizationHomology.Bridge

open PrTensor PrTensor.PrOp.Fam

namespace FamPseudo

variable {k : Type w} [CommRing k] {P : Surface.{w + 1} false → Prop}
  {V : FamPseudo k (Surface.forget.{w + 1} false) (Surface.continuous_comp.{w + 1} false) P}
  {A M : Pr.{w, w, w+1} k} [MonoidalCategory A.carrier] (Γ : V.PlaneMul A) (ι : V.InertIso)
  {S : Surface.{w + 1} false} (hM : V.HasValue S M) {c : Surface.plane.{w + 1} false ⟶ S}
  (hc : Surface.IsProperAtEnd c)

namespace Reading

variable {F G H : V.Frame}

/-- A component of a cell is the cell of the composites with the projection. -/
theorem cellApp_component {r r' : F ⟶ G} (p : Path r.hom r'.hom) (j : Fin G.card) (u : F ⟶ H)
    {s s' : H ⟶ G.member j} (h : r ≫ proj ι G j = u ≫ s) (h' : r' ≫ proj ι G j = u ≫ s')
    (q : Path s.hom s'.hom) (hpq : ∀ t, p t ≫ G.inert j = u.hom ≫ q t) (x : F.cats.total) :
    (cellApp (cell r r' (Path.Homotopic.Quotient.mk p)) x) j =
      eqToHom (congrArg (fun v : F ⟶ G.member j => (Hom.functor v.read).obj x (0 : Fin 1)) h) ≫
        cellApp (cell s s' (Path.Homotopic.Quotient.mk q)) ((Hom.functor u.read).obj x)
            (0 : Fin 1) ≫
          eqToHom (congrArg (fun v : F ⟶ G.member j => (Hom.functor v.read).obj x (0 : Fin 1))
            h').symm := by
  have key : whiskerRight (cell r r' (Path.Homotopic.Quotient.mk p)) (proj ι G j).read =
      eqToHom (congrArg Reading.read h) ≫ whiskerLeft u.read (cell s s'
        (Path.Homotopic.Quotient.mk q)) ≫ eqToHom (congrArg Reading.read h').symm := by
    rw [← cell_whiskerRight, ← cell_whiskerLeft, ← cell_congr h h']
    exact congrArg (cell _ _) (congrArg Path.Homotopic.Quotient.mk (Path.ext (funext hpq)))
  have e := congrArg (fun a => cellApp a x) key
  simp only [cellApp_comp, cellApp_eqToHom] at e
  refine (congrFun (cellApp_whiskerRight (cell r r' (Path.Homotopic.Quotient.mk p))
    (proj ι G j).read x) (0 : Fin 1)).symm.trans ((congrFun e (0 : Fin 1)).trans ?_)
  have e' : ∀ {a b : ∀ i : Fin 1, (G.member j).cats.cat i} (w : a = b),
      (eqToHom w : ∀ i, a i ⟶ b i) (0 : Fin 1) = eqToHom (congrFun w (0 : Fin 1)) :=
    fun w => by subst w; rfl
  rw [cellApp_whiskerLeft]
  exact congrArg₂ (· ≫ ·) (e' _) (congrArg₂ (· ≫ ·) rfl (e' _))

/-- A cell at equal objects. -/
theorem cellApp_point {f g : F.cats ⟶ G.cats} (a : f ⟶ g) {x y : F.cats.total} (h : x = y)
    (i : Fin G.card) :
    cellApp a x i = eqToHom (congrArg (fun z => (Hom.functor f).obj z i) h) ≫ cellApp a y i ≫
      eqToHom (congrArg (fun z => (Hom.functor g).obj z i) h).symm := by
  subst h
  exact ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- A component in which a cell moves nothing. -/
theorem cellApp_component_const {r r' : F ⟶ G} (p : Path r.hom r'.hom) (j : Fin G.card)
    {s : F ⟶ G.member j} (h : r ≫ proj ι G j = s) (h' : r' ≫ proj ι G j = s)
    (hpq : ∀ t, p t ≫ G.inert j = s.hom) (x : F.cats.total) :
    (cellApp (cell r r' (Path.Homotopic.Quotient.mk p)) x) j =
      eqToHom (congrArg (fun v : F ⟶ G.member j => (Hom.functor v.read).obj x (0 : Fin 1))
        (h.trans h'.symm)) := by
  refine (cellApp_component ι p j (𝟙 F) (h.trans (Category.id_comp s).symm)
    (h'.trans (Category.id_comp s).symm) (Path.refl s.hom)
    (fun t => (hpq t).trans (Category.id_comp _).symm) x).trans ?_
  rw [Path.Homotopic.Quotient.mk_refl, cell_refl]
  exact (congrArg (eqToHom _ ≫ ·) (Category.id_comp _)).trans (eqToHom_trans _ _)

end Reading

variable {Γ hM}

/-- The object `(m, a)`. -/
def point₂ (m : M.carrier) (a : A.carrier) : (twoMembers Γ hM).cats.total
  | ⟨0, _⟩ => m
  | ⟨1, _⟩ => a

/-- The object `(m, a, b)`. -/
def point₃ (m : M.carrier) (a b : A.carrier) : (threeMembers Γ hM).cats.total
  | ⟨0, _⟩ => m
  | ⟨1, _⟩ => a
  | ⟨2, _⟩ => b

/-- The object `(m, a, b, c)`. -/
def point₄ (m : M.carrier) (a b c : A.carrier) : (fourMembers Γ hM).cats.total
  | ⟨0, _⟩ => m
  | ⟨1, _⟩ => a
  | ⟨2, _⟩ => b
  | ⟨3, _⟩ => c

/-- The object `m`. -/
def point₁ (m : M.carrier) : (Frame.one hM).cats.total :=
  fun _ => m

variable (Γ hM)

theorem mulBesideHom_comp_inert_zero (t : I) :
    mulBesideHom S t ≫ (twoMembers Γ hM).inert (0 : Fin 2) =
      (Reading.proj ι (fourMembers Γ hM) 0).hom :=
  ((congrArg (_ ≫ ·) (inertHom_eq_pickHom _ _)).trans
    (Subtype.ext (funext fun i => by fin_cases i <;> rfl))).trans
      (inertHom_eq_pickHom (fourMembers Γ hM).fam.1 0).symm

theorem mulBesideHom_comp_inert_one (t : I) :
    mulBesideHom S t ≫ (twoMembers Γ hM).inert (1 : Fin 2) =
      (forgetThree ι Γ.hasValue hM).hom ≫ planesAssocPath t :=
  (congrArg (_ ≫ ·) (inertHom_eq_pickHom _ _)).trans
    (Subtype.ext (funext fun i => by fin_cases i <;> rfl))

theorem attachBesideHom_comp_inert_zero (d : PushData 2) :
    attachBesideHom c hc d ≫ (twoMembers Γ hM).inert (0 : Fin 2) =
      (firstThreeMembers ι Γ.hasValue hM).hom ≫ pushHomTwo c hc d :=
  (congrArg (_ ≫ ·) (inertHom_eq_pickHom _ _)).trans
    (Subtype.ext (funext fun i => by fin_cases i <;> rfl))

theorem attachBesideHom_comp_inert_one (d : PushData 2) :
    attachBesideHom c hc d ≫ (twoMembers Γ hM).inert (1 : Fin 2) =
      (Reading.proj ι (fourMembers Γ hM) 3).hom :=
  ((congrArg (_ ≫ ·) (inertHom_eq_pickHom _ _)).trans
    (Subtype.ext (funext fun i => by fin_cases i <;> rfl))).trans
      (inertHom_eq_pickHom (fourMembers Γ hM).fam.1 3).symm

theorem halfBesideHom_comp_inert_zero (a : IncreasingMap) (t : I) :
    halfBesideHom S a t ≫ (twoMembers Γ hM).inert (0 : Fin 2) =
      (Reading.proj ι (twoMembers Γ hM) 0).hom :=
  ((congrArg (_ ≫ ·) (inertHom_eq_pickHom _ _)).trans
    (Subtype.ext (funext fun i => by fin_cases i <;> rfl))).trans
      (inertHom_eq_pickHom (twoMembers Γ hM).fam.1 0).symm

theorem halfBesideHom_comp_inert_one (a : IncreasingMap) (t : I) :
    halfBesideHom S a t ≫ (twoMembers Γ hM).inert (1 : Fin 2) =
      (Reading.proj ι (twoMembers Γ hM) 1).hom ≫ (Disk2Op.unitIsotopy a t).toHom :=
  (congrArg (_ ≫ ·) (inertHom_eq_pickHom _ _)).trans
    ((Subtype.ext (funext fun i => by fin_cases i <;> rfl)).trans
      (congrArg (· ≫ _) (inertHom_eq_pickHom (twoMembers Γ hM).fam.1 1).symm))

theorem squeezeBesideHom_comp_inert_zero (t : I) :
    squeezeBesideHom c hc t ≫ (twoMembers Γ hM).inert (0 : Fin 2) =
      (Reading.proj ι (twoMembers Γ hM) 0).hom ≫ Mfld2Op.attachUnitPath c hc t :=
  (congrArg (_ ≫ ·) (inertHom_eq_pickHom _ _)).trans
    ((Subtype.ext (funext fun i => by fin_cases i <;> rfl)).trans
      (congrArg (· ≫ _) (inertHom_eq_pickHom (twoMembers Γ hM).fam.1 0).symm))

theorem squeezeBesideHom_comp_inert_one (t : I) :
    squeezeBesideHom c hc t ≫ (twoMembers Γ hM).inert (1 : Fin 2) =
      (Reading.proj ι (twoMembers Γ hM) 1).hom :=
  ((congrArg (_ ≫ ·) (inertHom_eq_pickHom _ _)).trans
    (Subtype.ext (funext fun i => by fin_cases i <;> rfl))).trans
      (inertHom_eq_pickHom (twoMembers Γ hM).fam.1 1).symm

variable (m : M.carrier) (a b b' : A.carrier)

theorem mulBesideCell_zero :
    cellApp (mulBesideCell Γ ι hM) (point₄ m a b b') (0 : Fin 2) = 𝟙 m :=
  (Reading.cellApp_component_const ι
    (G := twoMembers Γ hM) (r := splitFirst Γ ι hM ≫ attachMul Γ ι hM)
    (r' := splitSecond Γ ι hM ≫ attachMul Γ ι hM)
    (mulBesidePath S) (0 : Fin 2)
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (attachMul_proj_zero Γ ι hM)).trans
      (splitFirst_proj Γ ι hM 0)))
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (attachMul_proj_zero Γ ι hM)).trans
      (splitSecond_proj Γ ι hM 0)))
    (mulBesideHom_comp_inert_zero Γ ι hM) _).trans rfl

theorem mulBesideCell_one (hΓ : Γ.IsAlgebra ι) :
    cellApp (mulBesideCell Γ ι hM) (point₄ m a b b') (1 : Fin 2) = (α_ a b b').hom := by
  refine (Reading.cellApp_component ι
    (G := twoMembers Γ hM) (r := splitFirst Γ ι hM ≫ attachMul Γ ι hM)
    (r' := splitSecond Γ ι hM ≫ attachMul Γ ι hM)
    (mulBesidePath S) (1 : Fin 2)
    (H := Frame.planesThree Γ.hasValue) (forgetThree ι Γ.hasValue hM)
    (s := Γ.mulLeft ι ≫ Γ.mul) (s' := Γ.mulRight ι ≫ Γ.mul)
    ((((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (attachMul_proj_one Γ ι hM))).trans
      (Category.assoc _ _ _).symm).trans
      ((congrArg (· ≫ Γ.mul) (splitFirst_forgetTwo Γ ι hM)).trans (Category.assoc _ _ _)))
    ((((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (attachMul_proj_one Γ ι hM))).trans
      (Category.assoc _ _ _).symm).trans
      ((congrArg (· ≫ Γ.mul) (splitSecond_forgetTwo Γ ι hM)).trans (Category.assoc _ _ _)))
    planesAssocPath (mulBesideHom_comp_inert_one Γ ι hM) _).trans ?_
  exact (((Category.id_comp _).trans (Category.comp_id _)).trans
    (congrArg (fun z => cellApp z _ (0 : Fin 1)) hΓ.assoc)).trans rfl

theorem attachBesideCell_zero :
    cellApp (attachBesideCell Γ ι hM hc) (point₄ m a b b') (0 : Fin 2) =
      cellApp (assocCell Γ ι hM hc) (point₃ m a b) (0 : Fin 1) := by
  refine (Reading.cellApp_component ι
    (G := twoMembers Γ hM) (r := splitFirst Γ ι hM ≫ attachLeft Γ ι hM hc)
    (r' := attachFirst Γ ι hM hc ≫ attachLeft Γ ι hM hc)
    (attachBesidePath hc) (0 : Fin 2)
    (firstThreeMembers ι Γ.hasValue hM) (s := mulThenAttach Γ ι hM hc)
    (s' := attachTwice Γ ι hM hc)
    ((((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (attachLeft_proj_zero Γ ι hM hc))).trans
      (Category.assoc _ _ _).symm).trans
      ((congrArg (· ≫ attach Γ hM hc) (splitFirst_firstTwoMembers Γ ι hM)).trans
        (Category.assoc _ _ _)))
    ((((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (attachLeft_proj_zero Γ ι hM hc))).trans
      (Category.assoc _ _ _).symm).trans
      ((congrArg (· ≫ attach Γ hM hc) (attachFirst_firstTwoMembers Γ ι hM hc)).trans
        (Category.assoc _ _ _)))
    (Mfld2Op.attachAssocPath c hc)
    (fun t => attachBesideHom_comp_inert_zero Γ ι hM hc (PushData.attachMix t)) _).trans ?_
  exact ((Category.id_comp _).trans (Category.comp_id _)).trans
    ((Reading.cellApp_point (assocCell Γ ι hM hc) (y := point₃ m a b)
      (funext fun i => by fin_cases i <;> rfl) (0 : Fin 1)).trans
        ((Category.id_comp _).trans (Category.comp_id _)))

theorem attachBesideCell_one :
    cellApp (attachBesideCell Γ ι hM hc) (point₄ m a b b') (1 : Fin 2) = 𝟙 b' :=
  (Reading.cellApp_component_const ι
    (G := twoMembers Γ hM) (r := splitFirst Γ ι hM ≫ attachLeft Γ ι hM hc)
    (r' := attachFirst Γ ι hM hc ≫ attachLeft Γ ι hM hc)
    (attachBesidePath hc) (1 : Fin 2)
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (attachLeft_proj_one Γ ι hM hc)).trans
      (splitFirst_proj Γ ι hM 2)))
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (attachLeft_proj_one Γ ι hM hc)).trans
      (attachFirst_proj Γ ι hM hc 2)))
    (fun t => attachBesideHom_comp_inert_one Γ ι hM hc (PushData.attachMix t)) _).trans rfl

theorem halfFirstCell_zero :
    cellApp (halfFirstCell Γ ι hM) (point₂ m a) (0 : Fin 2) = 𝟙 m :=
  (Reading.cellApp_component_const ι
    (G := twoMembers Γ hM) (r := 𝟙 (twoMembers Γ hM))
    (r' := unitFirst Γ ι hM ≫ attachMul Γ ι hM)
    (halfFirstPath S) (0 : Fin 2)
    (s := Reading.proj ι (twoMembers Γ hM) 0) (Category.id_comp _)
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (attachMul_proj_zero Γ ι hM)).trans
      (unitFirst_proj Γ ι hM 0)))
    (halfBesideHom_comp_inert_zero Γ ι hM _) _).trans rfl

theorem halfFirstCell_one (hΓ : Γ.IsAlgebra ι) :
    cellApp (halfFirstCell Γ ι hM) (point₂ m a) (1 : Fin 2) = (λ_ a).inv := by
  refine (Reading.cellApp_component ι
    (G := twoMembers Γ hM) (r := 𝟙 (twoMembers Γ hM))
    (r' := unitFirst Γ ι hM ≫ attachMul Γ ι hM)
    (halfFirstPath S) (1 : Fin 2)
    (H := Frame.one Γ.hasValue) (Reading.proj ι (twoMembers Γ hM) 1)
    (s := 𝟙 (Frame.one Γ.hasValue))
    (s' := Γ.unitLeft ι ≫ Γ.mul)
    ((Category.id_comp _).trans (Category.comp_id _).symm)
    ((((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (attachMul_proj_one Γ ι hM))).trans
      (Category.assoc _ _ _).symm).trans
      ((congrArg (· ≫ Γ.mul) (unitFirst_forgetTwo Γ ι hM)).trans (Category.assoc _ _ _)))
    planesLeftUnitPath (halfBesideHom_comp_inert_one Γ ι hM _) _).trans ?_
  exact (((Category.id_comp _).trans (Category.comp_id _)).trans
    (congrArg (fun z => cellApp z _ (0 : Fin 1)) hΓ.leftUnit)).trans rfl

theorem halfSecondCell_zero :
    cellApp (halfSecondCell Γ ι hM) (point₂ m a) (0 : Fin 2) = 𝟙 m :=
  (Reading.cellApp_component_const ι
    (G := twoMembers Γ hM) (r := 𝟙 (twoMembers Γ hM))
    (r' := unitSecond Γ ι hM ≫ attachMul Γ ι hM)
    (halfSecondPath S) (0 : Fin 2)
    (s := Reading.proj ι (twoMembers Γ hM) 0) (Category.id_comp _)
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (attachMul_proj_zero Γ ι hM)).trans
      (unitSecond_proj Γ ι hM 0)))
    (halfBesideHom_comp_inert_zero Γ ι hM _) _).trans rfl

theorem halfSecondCell_one (hΓ : Γ.IsAlgebra ι) :
    cellApp (halfSecondCell Γ ι hM) (point₂ m a) (1 : Fin 2) = (ρ_ a).inv := by
  refine (Reading.cellApp_component ι
    (G := twoMembers Γ hM) (r := 𝟙 (twoMembers Γ hM))
    (r' := unitSecond Γ ι hM ≫ attachMul Γ ι hM)
    (halfSecondPath S) (1 : Fin 2)
    (H := Frame.one Γ.hasValue) (Reading.proj ι (twoMembers Γ hM) 1)
    (s := 𝟙 (Frame.one Γ.hasValue))
    (s' := Γ.unitRight ι ≫ Γ.mul)
    ((Category.id_comp _).trans (Category.comp_id _).symm)
    ((((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (attachMul_proj_one Γ ι hM))).trans
      (Category.assoc _ _ _).symm).trans
      ((congrArg (· ≫ Γ.mul) (unitSecond_forgetTwo Γ ι hM)).trans (Category.assoc _ _ _)))
    planesRightUnitPath (halfBesideHom_comp_inert_one Γ ι hM _) _).trans ?_
  exact (((Category.id_comp _).trans (Category.comp_id _)).trans
    (congrArg (fun z => cellApp z _ (0 : Fin 1)) hΓ.rightUnit)).trans rfl

theorem squeezeCell_zero :
    cellApp (squeezeCell Γ ι hM hc) (point₂ m a) (0 : Fin 2) =
      cellApp (unitCell Γ ι hM hc) (point₁ m) (0 : Fin 1) := by
  refine (Reading.cellApp_component ι
    (G := twoMembers Γ hM) (r := 𝟙 (twoMembers Γ hM))
    (r' := unitFirst Γ ι hM ≫ attachLeft Γ ι hM hc)
    (squeezePath hc) (0 : Fin 2)
    (H := Frame.one hM) (Reading.proj ι (twoMembers Γ hM) 0) (s := 𝟙 (Frame.one hM))
    (s' := attachUnit Γ ι hM ≫ attach Γ hM hc)
    ((Category.id_comp _).trans (Category.comp_id _).symm)
    ((((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (attachLeft_proj_zero Γ ι hM hc))).trans
      (Category.assoc _ _ _).symm).trans
      ((congrArg (· ≫ attach Γ hM hc) (unitFirst_firstTwoMembers Γ ι hM)).trans
        (Category.assoc _ _ _)))
    (Mfld2Op.attachUnitPath c hc) (squeezeBesideHom_comp_inert_zero Γ ι hM hc) _).trans ?_
  exact ((Category.id_comp _).trans (Category.comp_id _)).trans
    ((Reading.cellApp_point (unitCell Γ ι hM hc) (y := point₁ m)
      (funext fun i => by fin_cases i; rfl) (0 : Fin 1)).trans
        ((Category.id_comp _).trans (Category.comp_id _)))

theorem squeezeCell_one :
    cellApp (squeezeCell Γ ι hM hc) (point₂ m a) (1 : Fin 2) = 𝟙 a :=
  (Reading.cellApp_component_const ι
    (G := twoMembers Γ hM) (r := 𝟙 (twoMembers Γ hM))
    (r' := unitFirst Γ ι hM ≫ attachLeft Γ ι hM hc)
    (squeezePath hc) (1 : Fin 2)
    (s := Reading.proj ι (twoMembers Γ hM) 1) (Category.id_comp _)
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (attachLeft_proj_one Γ ι hM hc)).trans
      (unitFirst_proj Γ ι hM 2)))
    (squeezeBesideHom_comp_inert_one Γ ι hM hc) _).trans rfl

end FamPseudo

end FactorizationHomology.Bridge

end
