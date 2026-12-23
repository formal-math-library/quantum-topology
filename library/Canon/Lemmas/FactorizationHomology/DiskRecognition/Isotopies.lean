/-
The isomorphisms of the standard isotopies of discs.
-/
import Canon.Lemmas.FactorizationHomology.DiskRecognition.BoxCells
import Canon.Lemmas.FactorizationHomology.DiskRecognition.StandardMaps
import Canon.Lemmas.FactorizationHomology.DiskRecognition.StandardPaths
import Canon.Published2.DiscEmbeddings.HalfTurn

/-!
# The isomorphisms of the standard isotopies

The isotopies of associativity, of the units, of the exchange and of the full turn give natural
isomorphisms of the category of an algebra over the discs: `DiskFrame.assocIso`, `leftUnitIso`,
`rightUnitIso`, `braidIso` and `twistIso`.

* `cellApp_assoc`, `cellApp_leftUnit`, `cellApp_rightUnit`, `cellApp_braid`, `cellApp_twist`: the
  isomorphism of the isotopy after any reading is the isomorphism of the values.
-/

open CategoryTheory Simplicial Opposite InfinityCat

noncomputable section

namespace FactorizationHomology.DiskRecognition.DiskFrame

open PrTensor PrTensor.PrOp.Fam Bridge CellMap Disk2Op

universe w

variable {k : Type w} [CommRing k] {D : CellMap k (familyPart IsDiskFamily.{w} : SSet.{w + 2})}
  {A : CategoryTheory.Pr.{w, w, w+1} k} (F : DiskFrame D A) {n : ℕ} {G : Frame D}

variable {F} in
/-- Three readings depend on different planes. -/
structure Apart₃ (r s t : G ⟶ F.plane.frame) : Prop where
  h₁ : Apart r s
  h₂ : Apart r t
  h₃ : Apart s t

/-- The product of two readings. -/
abbrev mul (r s : G ⟶ F.plane.frame) (h : Apart r s) : G ⟶ F.plane.frame :=
  F.product.mul r s h

theorem mul_hom (r s : G ⟶ F.plane.frame) (h : Apart r s) :
    (F.mul r s h).hom = OperadicNerve.Fam.Hom.tuple (Y := planes 2) ![r.hom, s.hom] ≫
      mulMap.toHom :=
  congrArg (fun f => OperadicNerve.Fam.Hom.tuple (Y := planes 2) f ≫ mulMap.toHom)
    (funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩))

variable {F}

/-- The product of the first two of three readings, then with the third. -/
def mulLeft {r s t : G ⟶ F.plane.frame} (h : Apart₃ r s t) : G ⟶ F.plane.frame :=
  F.mul (F.mul r s h.h₁) t (F.product.apart_mul h.h₁ h.h₂ h.h₃)

/-- The product of the first of three readings with that of the last two. -/
def mulRight {r s t : G ⟶ F.plane.frame} (h : Apart₃ r s t) : G ⟶ F.plane.frame :=
  F.mul r (F.mul s t h.h₃) (F.product.apart_mul h.h₃ h.h₁.symm h.h₂.symm).symm

theorem mulLeft_hom {r s t : G ⟶ F.plane.frame} (h : Apart₃ r s t) : (mulLeft h).hom =
    OperadicNerve.Fam.Hom.tuple (Y := planes 2) ![OperadicNerve.Fam.Hom.tuple (Y := planes 2)
      ![r.hom, s.hom] ≫ mulMap.toHom, t.hom] ≫ mulMap.toHom :=
  (F.mul_hom _ _ _).trans (congrArg (fun f => OperadicNerve.Fam.Hom.tuple (Y := planes 2)
    ![f, t.hom] ≫ mulMap.toHom) (F.mul_hom r s h.h₁))

theorem mulRight_hom {r s t : G ⟶ F.plane.frame} (h : Apart₃ r s t) : (mulRight h).hom =
    OperadicNerve.Fam.Hom.tuple (Y := planes 2) ![r.hom, OperadicNerve.Fam.Hom.tuple
      (Y := planes 2) ![s.hom, t.hom] ≫ mulMap.toHom] ≫ mulMap.toHom :=
  (F.mul_hom _ _ _).trans (congrArg (fun f => OperadicNerve.Fam.Hom.tuple (Y := planes 2)
    ![r.hom, f] ≫ mulMap.toHom) (F.mul_hom s t h.h₃))

variable (F) in
theorem apart₃_proj : Apart₃ (F.proj (0 : Fin 3)) (F.proj 1) (F.proj 2) :=
  ⟨F.apart_proj (by decide), F.apart_proj (by decide), F.apart_proj (by decide)⟩

variable (F) in
/-- The isotopy of associativity. -/
def assocPath : Path (mulLeft F.apart₃_proj).hom (mulRight F.apart₃_proj).hom :=
  associativity.cast
    ((mulLeft_hom F.apart₃_proj).trans (congrArg (· ≫ mulMap.toHom) toHom_mulLeftMap).symm)
    ((mulRight_hom F.apart₃_proj).trans (congrArg (· ≫ mulMap.toHom) toHom_mulRightMap).symm)

variable (F) in
/-- The associator. -/
def assocIso (X Y Z : A.carrier) :
    (F.product.tensor.obj ((F.product.tensor.obj X).obj Y)).obj Z ≅
      (F.product.tensor.obj X).obj ((F.product.tensor.obj Y).obj Z) :=
  Pi.isoApp ((Frame.cell _ _ F.assocPath).1.app ![X, Y, Z]) 0

theorem Apart₃.isApart {r s t : G ⟶ F.plane.frame} (h : Apart₃ r s t) :
    IsOperadic.IsApart (X := ⟨planes 3, isDiskFamily_planes 3⟩) (B := fun _ => A)
      (A := fun _ => F.plane) ![r, s, t] where
  hom i j j' hj hj' := by
    fin_cases j <;> fin_cases j'
    exacts [rfl, (h.h₁.hom i hj hj').elim, (h.h₂.hom i hj hj').elim, (h.h₁.hom i hj' hj).elim,
      rfl, (h.h₃.hom i hj hj').elim, (h.h₂.hom i hj' hj).elim, (h.h₃.hom i hj' hj).elim, rfl]
  read i j j' hj hj' := by
    fin_cases j <;> fin_cases j'
    exacts [rfl, (h.h₁.read i hj hj').elim, (h.h₂.read i hj hj').elim, (h.h₁.read i hj' hj).elim,
      rfl, (h.h₃.read i hj hj').elim, (h.h₂.read i hj' hj).elim, (h.h₃.read i hj' hj).elim, rfl]

/-- The reading with three given components. -/
def triple {r s t : G ⟶ F.plane.frame} (h : Apart₃ r s t) : G ⟶ F.family 3 :=
  F.isOperadic.tuple (X := ⟨planes 3, isDiskFamily_planes 3⟩) (B := fun _ => A)
    (A := fun _ => F.plane) ![r, s, t] h.isApart

theorem triple_comp_proj {r s t : G ⟶ F.plane.frame} (h : Apart₃ r s t) (j : Fin 3) :
    triple h ≫ F.proj j = ![r, s, t] j :=
  F.isOperadic.tuple_comp_toMember (X := ⟨planes 3, isDiskFamily_planes 3⟩) (B := fun _ => A)
    (A := fun _ => F.plane) ![r, s, t] h.isApart j

theorem comp_mul_eq {E : Frame D} (f : E ⟶ G) {r s : G ⟶ F.plane.frame}
    {r' s' : E ⟶ F.plane.frame} (h : Apart r s) (h' : Apart r' s') (hr : f ≫ r = r')
    (hs : f ≫ s = s') : f ≫ F.mul r s h = F.mul r' s' h' := by
  subst hr hs
  exact F.product.comp_mul f r s h h'

theorem triple_comp_mulLeft {r s t : G ⟶ F.plane.frame} (h : Apart₃ r s t) :
    triple h ≫ mulLeft F.apart₃_proj = mulLeft h :=
  comp_mul_eq _ _ _ (comp_mul_eq _ _ h.h₁ (triple_comp_proj h 0) (triple_comp_proj h 1))
    (triple_comp_proj h 2)

theorem triple_comp_mulRight {r s t : G ⟶ F.plane.frame} (h : Apart₃ r s t) :
    triple h ≫ mulRight F.apart₃_proj = mulRight h :=
  comp_mul_eq _ _ _ (triple_comp_proj h 0)
    (comp_mul_eq _ _ h.h₃ (triple_comp_proj h 1) (triple_comp_proj h 2))

theorem cellApp_assoc {r s t : G ⟶ F.plane.frame} (h : Apart₃ r s t)
    (γ : Path (mulLeft h).hom (mulRight h).hom)
    (hγ : ∀ u, γ u = (triple h).hom ≫ (assocIsotopy u).toHom) (x : G.fam.total) :
    cellApp (Frame.cell (mulLeft h) (mulRight h) γ) x 0 = (F.assocIso ((Hom.functor r.read).obj x 0)
      ((Hom.functor s.read).obj x 0) ((Hom.functor t.read).obj x 0)).hom :=
  eq_of_heq (heq_cell_precomp (triple h) (triple_comp_mulLeft h) (triple_comp_mulRight h)
    F.assocPath γ hγ (funext fun j => by fin_cases j <;> rfl))

/-! ### The units -/

variable (F) in
/-- The unit, as a reading from the empty family. -/
def unitReading : emptyFrame F.isOperadic ⟶ F.plane.frame :=
  ⟨unitMap.toHom, Hom.ofObj F.unit, F.unitIso⟩

variable (F) in
/-- The reading to the empty family. -/
def toEmpty (G : Frame D) : G ⟶ emptyFrame F.isOperadic :=
  F.isOperadic.tuple (X := ⟨planes 0, isDiskFamily_planes 0⟩) (B := ![]) (A := fun j => j.elim0)
    (fun j => j.elim0) ⟨fun _ j => j.elim0, fun _ j => j.elim0⟩

variable (F) in
/-- The unit, as a reading from any frame. -/
def one (G : Frame D) : G ⟶ F.plane.frame :=
  F.toEmpty G ≫ F.unitReading

theorem comp_one {E : Frame D} (f : E ⟶ G) : f ≫ F.one G = F.one E :=
  (Category.assoc _ _ _).symm.trans (congrArg (· ≫ F.unitReading)
    (F.isOperadic.hom_ext (X := ⟨planes 0, isDiskFamily_planes 0⟩) (B := ![])
      (A := fun j => j.elim0) fun j => j.elim0))

theorem index_one_hom (G : Frame D) (i : Fin G.pt.1.1) :
    OperadicNerve.Fam.Hom.index (F.one G).hom i = none :=
  Option.eq_none_iff_forall_ne_some.2 fun _ hi => by
    obtain ⟨l, -⟩ := Option.bind_eq_some_iff.1
      ((OperadicNerve.Fam.Hom.index_comp (F.toEmpty G).hom unitMap.toHom i).symm.trans hi)
    exact l.elim0

theorem apart_one (r : G ⟶ F.plane.frame) : Apart (F.one G) r where
  hom i hi _ := Option.some_ne_none _ (hi.symm.trans (index_one_hom G i))
  read i hi _ := by
    obtain ⟨l, -⟩ := Option.bind_eq_some_iff.1
      ((Hom.index_comp (F.toEmpty G).read F.unitReading.read i).symm.trans hi)
    exact l.elim0

theorem one_hom (G : Frame D) : (F.one G).hom =
    OperadicNerve.Fam.Hom.tuple (Y := planes 0) (fun j => j.elim0) ≫ unitMap.toHom :=
  congrArg (fun f => OperadicNerve.Fam.Hom.tuple (Y := planes 0) f ≫ unitMap.toHom)
    (funext fun j => j.elim0)

variable (F) in
/-- The isotopy of the unit on the left. -/
def leftUnitPath : Path (Frame.Reading.hom (𝟙 F.plane.frame))
    (F.mul (F.one _) (𝟙 F.plane.frame) (apart_one _)).hom :=
  leftUnit.cast rfl ((F.mul_hom (F.one _) (𝟙 F.plane.frame) (apart_one _)).trans
    ((congrArg (fun f => OperadicNerve.Fam.Hom.tuple (Y := planes 2) ![f, 𝟙 (planes 1)] ≫
      mulMap.toHom) (one_hom F.plane.frame)).trans
        (congrArg (· ≫ mulMap.toHom) toHom_unitLeftMap).symm))

variable (F) in
/-- The isotopy of the unit on the right. -/
def rightUnitPath : Path (Frame.Reading.hom (𝟙 F.plane.frame))
    (F.mul (𝟙 F.plane.frame) (F.one _) (apart_one _).symm).hom :=
  rightUnit.cast rfl ((F.mul_hom (𝟙 F.plane.frame) (F.one _) (apart_one _).symm).trans
    ((congrArg (fun f => OperadicNerve.Fam.Hom.tuple (Y := planes 2) ![𝟙 (planes 1), f] ≫
      mulMap.toHom) (one_hom F.plane.frame)).trans
        (congrArg (· ≫ mulMap.toHom) toHom_unitRightMap).symm))

variable (F) in
/-- The unit on the left. -/
def leftUnitIso (X : A.carrier) : X ≅ (F.product.tensor.obj F.unit).obj X :=
  Pi.isoApp ((Frame.cell _ _ F.leftUnitPath).1.app fun _ => X) 0

variable (F) in
/-- The unit on the right. -/
def rightUnitIso (X : A.carrier) : X ≅ (F.product.tensor.obj X).obj F.unit :=
  Pi.isoApp ((Frame.cell _ _ F.rightUnitPath).1.app fun _ => X) 0

theorem cellApp_leftUnit (r : G ⟶ F.plane.frame)
    (γ : Path r.hom (F.mul (F.one G) r (apart_one r)).hom)
    (hγ : ∀ u, γ u = r.hom ≫ (unitIsotopy .exp u).toHom) (x : G.fam.total) :
    cellApp (Frame.cell r (F.mul (F.one G) r (apart_one r)) γ) x 0 =
      (F.leftUnitIso ((Hom.functor r.read).obj x 0)).hom :=
  eq_of_heq (heq_cell_precomp r (Category.comp_id r)
    (comp_mul_eq r (apart_one _) (apart_one r) (comp_one r) (Category.comp_id r)) F.leftUnitPath γ
    hγ (funext fun j => by obtain rfl : j = 0 := Subsingleton.elim _ _; rfl))

theorem cellApp_rightUnit (r : G ⟶ F.plane.frame)
    (γ : Path r.hom (F.mul r (F.one G) (apart_one r).symm).hom)
    (hγ : ∀ u, γ u = r.hom ≫ (unitIsotopy .negExp u).toHom) (x : G.fam.total) :
    cellApp (Frame.cell r (F.mul r (F.one G) (apart_one r).symm) γ) x 0 =
      (F.rightUnitIso ((Hom.functor r.read).obj x 0)).hom :=
  eq_of_heq (heq_cell_precomp r (Category.comp_id r)
    (comp_mul_eq r (apart_one _).symm (apart_one r).symm (Category.comp_id r) (comp_one r))
    F.rightUnitPath γ hγ (funext fun j => by obtain rfl : j = 0 := Subsingleton.elim _ _; rfl))

/-! ### The braiding and the twist -/

theorem Apart.isApart {r s : G ⟶ F.plane.frame} (h : Apart r s) :
    IsOperadic.IsApart (X := ⟨planes 2, isDiskFamily_planes 2⟩) (B := fun _ => A)
      (A := fun _ => F.plane) ![r, s] where
  hom i j j' hj hj' := by
    fin_cases j <;> fin_cases j'
    exacts [rfl, (h.hom i hj hj').elim, (h.hom i hj' hj).elim, rfl]
  read i j j' hj hj' := by
    fin_cases j <;> fin_cases j'
    exacts [rfl, (h.read i hj hj').elim, (h.read i hj' hj).elim, rfl]

/-- The reading with two given components. -/
def couple {r s : G ⟶ F.plane.frame} (h : Apart r s) : G ⟶ F.family 2 :=
  F.isOperadic.tuple (X := ⟨planes 2, isDiskFamily_planes 2⟩) (B := fun _ => A)
    (A := fun _ => F.plane) ![r, s] (Apart.isApart h)

theorem couple_comp_proj {r s : G ⟶ F.plane.frame} (h : Apart r s) (j : Fin 2) :
    couple h ≫ F.proj j = ![r, s] j :=
  F.isOperadic.tuple_comp_toMember (X := ⟨planes 2, isDiskFamily_planes 2⟩) (B := fun _ => A)
    (A := fun _ => F.plane) ![r, s] (Apart.isApart h) j

variable (F) in
theorem apart_zero_one : Apart (F.proj (0 : Fin 2)) (F.proj 1) :=
  F.apart_proj (by decide)

private theorem tuple_memberHom : OperadicNerve.Fam.Hom.tuple (Y := planes.{w + 1} 2)
    ![OperadicNerve.Fam.memberHom (planes 2) 0, OperadicNerve.Fam.memberHom (planes 2) 1] =
      𝟙 (planes 2) := by
  refine Eq.trans ?_ (OperadicNerve.Fam.Hom.tuple_memberHom (planes 2))
  exact congrArg _ (funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩))

variable (F) in
theorem mul_proj_hom : (F.mul _ _ F.apart_zero_one).hom = mulMap.toHom :=
  (F.mul_hom _ _ F.apart_zero_one).trans ((congrArg (· ≫ mulMap.toHom) tuple_memberHom).trans
    (Category.id_comp _))

variable (F) in
theorem mul_proj_symm_hom :
    (F.mul _ _ F.apart_zero_one.symm).hom = swapMap.toHom ≫ mulMap.toHom :=
  (F.mul_hom _ _ F.apart_zero_one.symm).trans (congrArg (· ≫ mulMap.toHom) toHom_swapMap).symm

variable (F) in
/-- The half-turn of two discs. -/
def braidPath : Path (F.mul _ _ F.apart_zero_one).hom (F.mul _ _ F.apart_zero_one.symm).hom :=
  Published2.DiscEmbeddings.halfTurn.cast F.mul_proj_hom F.mul_proj_symm_hom

variable (F) in
/-- The braiding. -/
def braidIso (X Y : A.carrier) :
    (F.product.tensor.obj X).obj Y ≅ (F.product.tensor.obj Y).obj X :=
  Pi.isoApp ((Frame.cell _ _ F.braidPath).1.app ![X, Y]) 0

theorem cellApp_braid {r s : G ⟶ F.plane.frame} (h : Apart r s)
    (γ : Path (F.mul r s h).hom (F.mul s r h.symm).hom)
    (hγ : ∀ u, γ u = (couple h).hom ≫ (braidIsotopy u).toHom) (x : G.fam.total) :
    cellApp (Frame.cell (F.mul r s h) (F.mul s r h.symm) γ) x 0 =
      (F.braidIso ((Hom.functor r.read).obj x 0) ((Hom.functor s.read).obj x 0)).hom :=
  eq_of_heq (heq_cell_precomp (couple h)
    (comp_mul_eq _ F.apart_zero_one h (couple_comp_proj h 0) (couple_comp_proj h 1))
    (comp_mul_eq _ F.apart_zero_one.symm h.symm (couple_comp_proj h 1) (couple_comp_proj h 0))
    F.braidPath γ hγ (funext fun j => by fin_cases j <;> rfl))

variable (F) in
/-- The full turn of a disc. -/
def twistPath : Path (Frame.Reading.hom (𝟙 F.plane.frame))
    (Frame.Reading.hom (𝟙 F.plane.frame)) :=
  fullTurn

variable (F) in
/-- The twist. -/
def twistIso (X : A.carrier) : X ≅ X :=
  Pi.isoApp ((Frame.cell _ _ F.twistPath).1.app fun _ => X) 0

theorem cellApp_twist (r : G ⟶ F.plane.frame) (γ : Path r.hom r.hom)
    (hγ : ∀ u, γ u = r.hom ≫ (rotationIsotopy u).toHom) (x : G.fam.total) :
    cellApp (Frame.cell r r γ) x 0 = (F.twistIso ((Hom.functor r.read).obj x 0)).hom :=
  eq_of_heq (heq_cell_precomp r (Category.comp_id r) (Category.comp_id r) F.twistPath γ hγ
    (funext fun j => by obtain rfl : j = 0 := Subsingleton.elim _ _; rfl))

end FactorizationHomology.DiskRecognition.DiskFrame

end
