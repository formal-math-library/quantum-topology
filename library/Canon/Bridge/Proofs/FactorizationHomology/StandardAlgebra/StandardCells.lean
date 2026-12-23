import Canon.Bridge.Proofs.FactorizationHomology.StandardAlgebra.StandardEdges

/-!
# The structure isomorphisms of comodules from the regrouping of pure tensors

On pure tensors the isomorphisms of the standard morphisms are the evident ones, so the
isomorphisms of composites give the associator, the unitors and the braiding of comodules.

* `FactorizationHomology.Bridge.compXi`: two compatible morphisms composed;
* `braid_equation`, `assoc_equation`, `unitLeft_equation`, `unitRight_equation`.
-/

universe w

open CategoryTheory Limits MonoidalCategory TensorProduct PrTensor PrTensor.PrOp.Fam

noncomputable section

namespace FactorizationHomology.Bridge

variable (k : Type w) [Field k] (H : Type w) [CommRing H] [HopfAlgebra k H]

section Value

variable {X Y Z : CompFam.{w}}

/-- A pure tensor, as a vector of the value at a morphism. -/
def valueAt (f : X ⟶ Y) (W : (repFam k H X).total) (v : ∀ i, (W i).module) (j : Fin Y.card) :
    ((Hom.functor (repHom k H f)).obj W j).module :=
  pureAt k H f W v j

theorem valueAt_hom_ext (f : X ⟶ Y) (W : (repFam k H X).total) (j : Fin Y.card)
    {U : Canon.AlgebraicRep (memberGroup k H Y j)}
    {p q : (Hom.functor (repHom k H f)).obj W j ⟶ U}
    (h : ∀ v, p.hom (valueAt k H f W v j) = q.hom (valueAt k H f W v j)) : p = q :=
  repHom_hom_ext k H f W j h

theorem repHom_map_valueAt (f : X ⟶ Y) {W W' : (repFam k H X).total} (u : W ⟶ W')
    (v : ∀ i, (W i).module) (j : Fin Y.card) :
    ((Hom.functor (repHom k H f)).map u j).hom (valueAt k H f W v j) =
      valueAt k H f W' (fun i => (u i).hom (v i)) j :=
  repHom_map_pureAt k H f u v j

theorem repCellOf_valueAt {f : X ⟶ Y} {g : Y ⟶ Z} {h : X ⟶ Z} (e : f ≫ g = h)
    (W : (repFam k H X).total) (v : ∀ i, (W i).module) (l : Fin Z.card) :
    (cellApp (repCellOf k H e) W l).hom (valueAt k H h W v l) =
      valueAt k H g ((Hom.functor (repHom k H f)).obj W) (valueAt k H f W v) l :=
  repCellOf_pureAt k H e W v l

theorem repUnit_valueAt (W : (repFam k H X).total) (v : ∀ i, (W i).module) (l : Fin X.card) :
    (cellApp (repUnit k H X) W l).hom (valueAt k H (𝟙 X) W v l) = v l :=
  repUnit_pureAt k H W v l

variable {n m : ℕ} (f : stdComp.{w} n ⟶ stdComp m) (W : (repFam k H (stdComp.{w} n)).total)
  (j : Fin m) (v : ∀ i, (W i).module)

theorem emptyFibre_valueAt (h : CompFam.fibreList f j = []) :
    (emptyFibre k H f W j h).hom.hom (valueAt k H f W v j) = (1 : k) :=
  emptyFibre_pureAt k H f W j h v

theorem singleFibre_valueAt (i : {i : Fin n // f.index i = some j})
    (h : CompFam.fibreList f j = [i]) :
    (singleFibre k H f W j i h).hom.hom (valueAt k H f W v j) = v i.1 :=
  singleFibre_pureAt k H f W j i h v

theorem pairFibre_valueAt (i i' : {i : Fin n // f.index i = some j})
    (h : CompFam.fibreList f j = [i, i']) :
    (pairFibre k H f W j i i' h).hom.hom (valueAt k H f W v j) =
      (v i.1 ⊗ₜ[k] v i'.1 : (W i.1).module ⊗[k] (W i'.1).module) :=
  pairFibre_pureAt k H f W j i i' h v

end Value

section Comp

variable {a b c : Tagged.{w}} {f : a ⟶ b} {g : b ⟶ c} {h : a ⟶ c} (e : f ≫ g = h)
  {f' : stdValue k H a ⟶ stdValue k H b} {g' : stdValue k H b ⟶ stdValue k H c}
  (ξf : stdTo k H a ≫ repHom k H f.hom ⟶ f' ≫ stdTo k H b)
  (ξg : stdTo k H b ≫ repHom k H g.hom ⟶ g' ≫ stdTo k H c)

/-- Two compatible morphisms composed. -/
def compXi : stdTo k H a ≫ repHom k H h.hom ⟶ (f' ≫ g') ≫ stdTo k H c :=
  whiskerLeft (stdTo k H a) ((repTagged k H).cell e) ≫ whiskerRight ξf (repHom k H g.hom) ≫
    whiskerLeft f' ξg

theorem cellApp_compXi (x : (stdValue k H a).total) :
    cellApp (compXi k H e ξf ξg) x =
      cellApp ((repTagged k H).cell e) ((Hom.functor (stdTo k H a)).obj x) ≫
        (Hom.functor (repHom k H g.hom)).map (cellApp ξf x) ≫
          cellApp ξg ((Hom.functor f').obj x) :=
  (cellApp_comp _ _ x).trans (congrArg₂ (· ≫ ·) (cellApp_whiskerLeft _ _ x)
    ((cellApp_comp _ _ x).trans
      (congrArg₂ (· ≫ ·) (cellApp_whiskerRight _ _ x) (cellApp_whiskerLeft _ _ x))))

/-- A composite at a pure tensor: first the inner isomorphisms, then the outer one. -/
theorem composite_valueAt (x : (stdValue k H a).total)
    (v : ∀ i, ((Hom.functor (stdTo k H a)).obj x i).module) (j : Fin (tagComp c).card) :
    ((cellApp ((repTagged k H).cell e) ((Hom.functor (stdTo k H a)).obj x) ≫
        (Hom.functor (repHom k H g.hom)).map (cellApp ξf x) ≫
          cellApp ξg ((Hom.functor f').obj x)) j).hom
        (valueAt k H h.hom ((Hom.functor (stdTo k H a)).obj x) v j) =
      (cellApp ξg ((Hom.functor f').obj x) j).hom
        (valueAt k H g.hom ((Hom.functor (f' ≫ stdTo k H b)).obj x)
          (fun i => (cellApp ξf x i).hom
            (valueAt k H f.hom ((Hom.functor (stdTo k H a)).obj x) v i)) j) := by
  refine congrArg (cellApp ξg ((Hom.functor f').obj x) j).hom ?_
  refine (congrArg ((Hom.functor (repHom k H g.hom)).map (cellApp ξf x) j).hom
    (repCellOf_valueAt k H (congrArg InducedCategory.Hom.hom e)
      ((Hom.functor (stdTo k H a)).obj x) v j)).trans ?_
  exact repHom_map_valueAt k H g.hom (cellApp ξf x) _ j

/-- Two compatible morphisms composed, at a pure tensor. -/
theorem compXi_valueAt (x : (stdValue k H a).total)
    (v : ∀ i, ((Hom.functor (stdTo k H a)).obj x i).module) (j : Fin (tagComp c).card) :
    (cellApp (compXi k H e ξf ξg) x j).hom
        (valueAt k H h.hom ((Hom.functor (stdTo k H a)).obj x) v j) =
      (cellApp ξg ((Hom.functor f').obj x) j).hom
        (valueAt k H g.hom ((Hom.functor (f' ≫ stdTo k H b)).obj x)
          (fun i => (cellApp ξf x i).hom
            (valueAt k H f.hom ((Hom.functor (stdTo k H a)).obj x) v i)) j) := by
  have he : cellApp (compXi k H e ξf ξg) x j = _ := congrFun (cellApp_compXi k H e ξf ξg x) j
  exact (LinearMap.congr_fun (congrArg Canon.AlgebraicRep.Hom.hom he) _).trans
    (composite_valueAt k H e ξf ξg x v j)

end Comp

/-- The unit isomorphism as a compatibility of the identities. -/
abbrev idXi (a : Tagged.{w}) :
    stdTo k H a ≫ repHom k H (𝟙 (tagComp a)) ⟶ 𝟙 (stdValue k H a) ≫ stdTo k H a :=
  whiskerLeft (stdTo k H a) (repUnit k H (tagComp a))

theorem mulXi_valueAt (x : (pair (comodPr k H) (comodPr k H)).total)
    (v : ∀ i, (toReps k H 2 x i).module) :
    (cellApp (mulXi k H) x (⟨0, by decide⟩ : Fin 1)).hom
        (valueAt k H mulM.hom (toReps k H 2 x) v (⟨0, by decide⟩ : Fin 1)) =
      ((v (0 : Fin 2) : (x 0 : Comod.{w, w, w} k H).carrier) ⊗ₜ[k]
        (v (1 : Fin 2) : (x 1 : Comod.{w, w, w} k H).carrier)) :=
  (congrArg (powTensor k H (x 0) (x 1)).hom.hom
    (pairFibre_valueAt k H mulM.hom (toReps k H 2 x) (⟨0, by decide⟩ : Fin 1) v
      ⟨⟨0, by decide⟩, rfl⟩ ⟨⟨1, by decide⟩, rfl⟩ rfl) :)

theorem swapXi_valueAt_left (x : (pair (comodPr k H) (comodPr k H)).total)
    (v : ∀ i, (toReps k H 2 x i).module) :
    (cellApp (swapXi k H) x (⟨0, by decide⟩ : Fin 2)).hom
        (valueAt k H swapM.hom (toReps k H 2 x) v (⟨0, by decide⟩ : Fin 2)) = v (1 : Fin 2) :=
  (singleFibre_valueAt k H swapM.hom (toReps k H 2 x) (⟨0, by decide⟩ : Fin 2) v
    ⟨⟨1, by decide⟩, rfl⟩ rfl :)

theorem swapXi_valueAt_right (x : (pair (comodPr k H) (comodPr k H)).total)
    (v : ∀ i, (toReps k H 2 x i).module) :
    (cellApp (swapXi k H) x (⟨1, by decide⟩ : Fin 2)).hom
        (valueAt k H swapM.hom (toReps k H 2 x) v (⟨1, by decide⟩ : Fin 2)) = v (0 : Fin 2) :=
  (singleFibre_valueAt k H swapM.hom (toReps k H 2 x) (⟨1, by decide⟩ : Fin 2) v
    ⟨⟨0, by decide⟩, rfl⟩ rfl :)

theorem mulLeftXi_valueAt_left (x : (triple (comodPr k H) (comodPr k H) (comodPr k H)).total)
    (v : ∀ i, (toReps k H 3 x i).module) :
    (cellApp (mulLeftXi k H) x (⟨0, by decide⟩ : Fin 2)).hom
        (valueAt k H mulLeftM.hom (toReps k H 3 x) v (⟨0, by decide⟩ : Fin 2)) =
      ((v (0 : Fin 3) : (x 0 : Comod.{w, w, w} k H).carrier) ⊗ₜ[k]
        (v (1 : Fin 3) : (x 1 : Comod.{w, w, w} k H).carrier)) :=
  (congrArg (powTensor k H (x 0) (x 1)).hom.hom
    (pairFibre_valueAt k H mulLeftM.hom (toReps k H 3 x) (⟨0, by decide⟩ : Fin 2) v
      ⟨⟨0, by decide⟩, rfl⟩ ⟨⟨1, by decide⟩, rfl⟩ rfl) :)

theorem mulLeftXi_valueAt_right (x : (triple (comodPr k H) (comodPr k H) (comodPr k H)).total)
    (v : ∀ i, (toReps k H 3 x i).module) :
    (cellApp (mulLeftXi k H) x (⟨1, by decide⟩ : Fin 2)).hom
        (valueAt k H mulLeftM.hom (toReps k H 3 x) v (⟨1, by decide⟩ : Fin 2)) = v (2 : Fin 3) :=
  (singleFibre_valueAt k H mulLeftM.hom (toReps k H 3 x) (⟨1, by decide⟩ : Fin 2) v
    ⟨⟨2, by decide⟩, rfl⟩ rfl :)

theorem mulRightXi_valueAt_left (x : (triple (comodPr k H) (comodPr k H) (comodPr k H)).total)
    (v : ∀ i, (toReps k H 3 x i).module) :
    (cellApp (mulRightXi k H) x (⟨0, by decide⟩ : Fin 2)).hom
        (valueAt k H mulRightM.hom (toReps k H 3 x) v (⟨0, by decide⟩ : Fin 2)) = v (0 : Fin 3) :=
  (singleFibre_valueAt k H mulRightM.hom (toReps k H 3 x) (⟨0, by decide⟩ : Fin 2) v
    ⟨⟨0, by decide⟩, rfl⟩ rfl :)

theorem mulRightXi_valueAt_right (x : (triple (comodPr k H) (comodPr k H) (comodPr k H)).total)
    (v : ∀ i, (toReps k H 3 x i).module) :
    (cellApp (mulRightXi k H) x (⟨1, by decide⟩ : Fin 2)).hom
        (valueAt k H mulRightM.hom (toReps k H 3 x) v (⟨1, by decide⟩ : Fin 2)) =
      ((v (1 : Fin 3) : (x 1 : Comod.{w, w, w} k H).carrier) ⊗ₜ[k]
        (v (2 : Fin 3) : (x 2 : Comod.{w, w, w} k H).carrier)) :=
  (congrArg (powTensor k H (x 1) (x 2)).hom.hom
    (pairFibre_valueAt k H mulRightM.hom (toReps k H 3 x) (⟨1, by decide⟩ : Fin 2) v
      ⟨⟨1, by decide⟩, rfl⟩ ⟨⟨2, by decide⟩, rfl⟩ rfl) :)

theorem unitLeftXi_valueAt_left (x : (single (comodPr k H)).total)
    (v : ∀ i, (toReps k H 1 x i).module) :
    (cellApp (unitLeftXi k H) x (⟨0, by decide⟩ : Fin 2)).hom
        (valueAt k H unitLeftM.hom (toReps k H 1 x) v (⟨0, by decide⟩ : Fin 2)) = (1 : k) :=
  (congrArg (powTrivial k H).hom.hom
    (emptyFibre_valueAt k H unitLeftM.hom (toReps k H 1 x) (⟨0, by decide⟩ : Fin 2) v rfl) :)

theorem unitLeftXi_valueAt_right (x : (single (comodPr k H)).total)
    (v : ∀ i, (toReps k H 1 x i).module) :
    (cellApp (unitLeftXi k H) x (⟨1, by decide⟩ : Fin 2)).hom
        (valueAt k H unitLeftM.hom (toReps k H 1 x) v (⟨1, by decide⟩ : Fin 2)) = v (0 : Fin 1) :=
  (singleFibre_valueAt k H unitLeftM.hom (toReps k H 1 x) (⟨1, by decide⟩ : Fin 2) v
    ⟨⟨0, by decide⟩, rfl⟩ rfl :)

theorem unitRightXi_valueAt_left (x : (single (comodPr k H)).total)
    (v : ∀ i, (toReps k H 1 x i).module) :
    (cellApp (unitRightXi k H) x (⟨0, by decide⟩ : Fin 2)).hom
        (valueAt k H unitRightM.hom (toReps k H 1 x) v (⟨0, by decide⟩ : Fin 2)) = v (0 : Fin 1) :=
  (singleFibre_valueAt k H unitRightM.hom (toReps k H 1 x) (⟨0, by decide⟩ : Fin 2) v
    ⟨⟨0, by decide⟩, rfl⟩ rfl :)

theorem unitRightXi_valueAt_right (x : (single (comodPr k H)).total)
    (v : ∀ i, (toReps k H 1 x i).module) :
    (cellApp (unitRightXi k H) x (⟨1, by decide⟩ : Fin 2)).hom
        (valueAt k H unitRightM.hom (toReps k H 1 x) v (⟨1, by decide⟩ : Fin 2)) = (1 : k) :=
  (congrArg (powTrivial k H).hom.hom
    (emptyFibre_valueAt k H unitRightM.hom (toReps k H 1 x) (⟨1, by decide⟩ : Fin 2) v rfl) :)

theorem tmul_eq {A B : Comod.{w, w, w} k H} {p p' : A.carrier} {q q' : B.carrier} (h : p = p')
    (h' : q = q') : (p ⊗ₜ[k] q : A.carrier ⊗[k] B.carrier) = p' ⊗ₜ[k] q' :=
  congrArg₂ (fun a b => a ⊗ₜ[k] b) h h'

theorem swap_mul : swapM.{w} ≫ mulM = mulM :=
  (eq_stdMor _).trans (congrArg stdMor (funext fun i => by
    match i with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl))

/-- The exchange before the tensor product gives the braiding. -/
theorem braid_equation (x : (pair (comodPr k H) (comodPr k H)).total) :
    cellApp ((repTagged k H).cell swap_mul) (toReps k H 2 x) ≫
        (Hom.functor (repHom k H mulM.hom)).map (cellApp (swapXi k H) x) ≫
          cellApp (mulXi k H)
            ((Hom.functor (Hom.swap (comodPr k H) (comodPr k H))).obj x) =
      cellApp (mulXi k H) x ≫ (Hom.functor (stdTo k H (stdTag 1))).map
        (cellApp (braidingCell (comodPr k H) (isCocontinuousMultilinear_comodTensor k H)) x) :=
  funext fun j => match j with
  | ⟨0, _⟩ => valueAt_hom_ext k H mulM.hom (toReps k H 2 x) (⟨0, by decide⟩ : Fin 1) fun v => by
    refine (composite_valueAt k H swap_mul (swapXi k H) (mulXi k H) x v
      (⟨0, by decide⟩ : Fin 1)).trans ?_
    refine (mulXi_valueAt k H _ _).trans ?_
    refine (tmul_eq k H (A := x 1) (B := x 0)
      (swapXi_valueAt_left k H x v) (swapXi_valueAt_right k H x v)).trans ?_
    exact (congrArg ((Hom.functor (stdTo k H (stdTag 1))).map (cellApp (braidingCell (comodPr k H)
      (isCocontinuousMultilinear_comodTensor k H)) x) (⟨0, by decide⟩ : Fin 1)).hom
      (mulXi_valueAt k H x v)).symm

theorem unitLeft_mul : unitLeftM.{w} ≫ mulM = 𝟙 (stdTag 1) :=
  (eq_stdMor _).trans ((congrArg stdMor (funext fun i => by
    match i with
    | ⟨0, _⟩ => rfl)).trans (eq_stdMor _).symm)

/-- The unit on the left before the tensor product gives the inverse of the left unitor. -/
theorem unitLeft_equation (x : (single (comodPr k H)).total) :
    cellApp ((repTagged k H).cell unitLeft_mul) (toReps k H 1 x) ≫
        (Hom.functor (repHom k H mulM.hom)).map (cellApp (unitLeftXi k H) x) ≫
          cellApp (mulXi k H) ((Hom.functor (unitLeftHom (comodPr k H))).obj x) =
      cellApp (idXi k H (stdTag 1)) x ≫ (Hom.functor (stdTo k H (stdTag 1))).map
        (cellApp (Groupoid.inv (leftUnitorCell (comodPr k H)
          (isCocontinuousMultilinear_comodTensor k H))) x) :=
  funext fun j => match j with
  | ⟨0, _⟩ => valueAt_hom_ext k H (𝟙 (stdComp 1)) (toReps k H 1 x) (⟨0, by decide⟩ : Fin 1)
      fun v => by
    refine (composite_valueAt k H unitLeft_mul (unitLeftXi k H) (mulXi k H) x v
      (⟨0, by decide⟩ : Fin 1)).trans ?_
    refine (mulXi_valueAt k H _ _).trans ?_
    refine (tmul_eq k H (A := 𝟙_ (Comod.{w, w, w} k H)) (B := x 0)
      (unitLeftXi_valueAt_left k H x v) (unitLeftXi_valueAt_right k H x v)).trans ?_
    exact (congrArg ((Hom.functor (stdTo k H (stdTag 1))).map (cellApp
      (Groupoid.inv (leftUnitorCell (comodPr k H) (isCocontinuousMultilinear_comodTensor k H))) x)
        (⟨0, by decide⟩ : Fin 1)).hom
      (repUnit_valueAt k H (toReps k H 1 x) v (⟨0, by decide⟩ : Fin 1))).symm

theorem unitRight_mul : unitRightM.{w} ≫ mulM = 𝟙 (stdTag 1) :=
  (eq_stdMor _).trans ((congrArg stdMor (funext fun i => by
    match i with
    | ⟨0, _⟩ => rfl)).trans (eq_stdMor _).symm)

/-- The unit on the right before the tensor product gives the inverse of the right unitor. -/
theorem unitRight_equation (x : (single (comodPr k H)).total) :
    cellApp ((repTagged k H).cell unitRight_mul) (toReps k H 1 x) ≫
        (Hom.functor (repHom k H mulM.hom)).map (cellApp (unitRightXi k H) x) ≫
          cellApp (mulXi k H) ((Hom.functor (unitRightHom (comodPr k H))).obj x) =
      cellApp (idXi k H (stdTag 1)) x ≫ (Hom.functor (stdTo k H (stdTag 1))).map
        (cellApp (Groupoid.inv (rightUnitorCell (comodPr k H)
          (isCocontinuousMultilinear_comodTensor k H))) x) :=
  funext fun j => match j with
  | ⟨0, _⟩ => valueAt_hom_ext k H (𝟙 (stdComp 1)) (toReps k H 1 x) (⟨0, by decide⟩ : Fin 1)
      fun v => by
    refine (composite_valueAt k H unitRight_mul (unitRightXi k H) (mulXi k H) x v
      (⟨0, by decide⟩ : Fin 1)).trans ?_
    refine (mulXi_valueAt k H _ _).trans ?_
    refine (tmul_eq k H (A := x 0) (B := 𝟙_ (Comod.{w, w, w} k H))
      (unitRightXi_valueAt_left k H x v) (unitRightXi_valueAt_right k H x v)).trans ?_
    exact (congrArg ((Hom.functor (stdTo k H (stdTag 1))).map (cellApp
      (Groupoid.inv (rightUnitorCell (comodPr k H) (isCocontinuousMultilinear_comodTensor k H))) x)
        (⟨0, by decide⟩ : Fin 1)).hom
      (repUnit_valueAt k H (toReps k H 1 x) v (⟨0, by decide⟩ : Fin 1))).symm

theorem mulLeft_mul : mulLeftM.{w} ≫ mulM = stdMor fun _ => some (0 : Fin 1) :=
  (eq_stdMor _).trans (congrArg stdMor (funext fun i => by
    match i with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
    | ⟨2, _⟩ => rfl))

theorem mulRight_mul : mulRightM.{w} ≫ mulM = stdMor fun _ => some (0 : Fin 1) :=
  (eq_stdMor _).trans (congrArg stdMor (funext fun i => by
    match i with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
    | ⟨2, _⟩ => rfl))

/-- The two ways to multiply three objects differ by the associator. -/
theorem assoc_equation (x : (triple (comodPr k H) (comodPr k H) (comodPr k H)).total) :
    cellApp ((repTagged k H).cell mulRight_mul) (toReps k H 3 x) ≫
        (Hom.functor (repHom k H mulM.hom)).map (cellApp (mulRightXi k H) x) ≫
          cellApp (mulXi k H) ((Hom.functor (tensorRightHom (comodPr k H)
            (isCocontinuousMultilinear_comodTensor k H))).obj x) =
      cellApp (compXi k H mulLeft_mul (mulLeftXi k H) (mulXi k H)) x ≫
        (Hom.functor (stdTo k H (stdTag 1))).map (cellApp (associatorCell (comodPr k H)
          (isCocontinuousMultilinear_comodTensor k H)) x) :=
  funext fun j => match j with
  | ⟨0, _⟩ => valueAt_hom_ext k H (stdMor (n := 3) (m := 1) fun _ => some (0 : Fin 1)).hom
      (toReps k H 3 x) (⟨0, by decide⟩ : Fin 1) fun v => by
    refine (composite_valueAt k H mulRight_mul (mulRightXi k H) (mulXi k H) x v
      (⟨0, by decide⟩ : Fin 1)).trans ?_
    refine (mulXi_valueAt k H _ _).trans ?_
    refine (tmul_eq k H (A := x 0) (B := (x 1 : Comod.{w, w, w} k H) ⊗ (x 2 : Comod.{w, w, w} k H))
      (mulRightXi_valueAt_left k H x v) (mulRightXi_valueAt_right k H x v)).trans ?_
    have hL : (cellApp (compXi k H mulLeft_mul (mulLeftXi k H) (mulXi k H)) x
          (⟨0, by decide⟩ : Fin 1)).hom
        (valueAt k H (stdMor (n := 3) (m := 1) fun _ => some (0 : Fin 1)).hom (toReps k H 3 x) v
          (⟨0, by decide⟩ : Fin 1)) =
        (((v (0 : Fin 3) : (x 0 : Comod.{w, w, w} k H).carrier) ⊗ₜ[k]
          (v (1 : Fin 3) : (x 1 : Comod.{w, w, w} k H).carrier)) ⊗ₜ[k]
          (v (2 : Fin 3) : (x 2 : Comod.{w, w, w} k H).carrier)) := by
      refine (compXi_valueAt k H mulLeft_mul (mulLeftXi k H) (mulXi k H) x v
        (⟨0, by decide⟩ : Fin 1)).trans ((mulXi_valueAt k H _ _).trans ?_)
      exact tmul_eq k H (A := (x 0 : Comod.{w, w, w} k H) ⊗ (x 1 : Comod.{w, w, w} k H)) (B := x 2)
        (mulLeftXi_valueAt_left k H x v) (mulLeftXi_valueAt_right k H x v)
    exact (congrArg ((Hom.functor (stdTo k H (stdTag 1))).map (cellApp
      (associatorCell (comodPr k H) (isCocontinuousMultilinear_comodTensor k H)) x)
        (⟨0, by decide⟩ : Fin 1)).hom hL).symm

end FactorizationHomology.Bridge

end
