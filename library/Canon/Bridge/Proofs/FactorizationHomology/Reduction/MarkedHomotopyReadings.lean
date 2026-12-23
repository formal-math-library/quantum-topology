/-
The gauged map on marked surfaces at homotopies and identities of families of planes.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedTriangleReadings
import Canon.PrTensor.OperadTriangles

/-!
# Homotopies and identities under prescriptions

At a triangle with an identity edge the gauged map is the homotopy of the isomorphism of the data
read through the prescriptions, and at an identity the trivial prescription is the one by the
comparison of the data at that identity.  Homotopies read between equal families are the same.

* `homotopy_readHom`: a homotopy read between equal families.
* `PiecesPseudo.selfCell_unit`, `PiecesPseudo.gauged_app_partHomotopy`.
* `PiecesPseudo.exists_replacement`: every replacement is one by a morphism read at the planes.
-/

universe w

open CategoryTheory Simplicial Opposite InfinityCat InfinityCat.OperadicNerve

noncomputable section

namespace FactorizationHomology.Bridge

open PrTensor PrTensor.PrOp.Fam MarkedPointSurface

section Read

variable {k : Type w} [CommRing k] {X Y X' Y' : PrOp.Fam.{w} k} (hX : X = X') (hY : Y = Y')

/-- An identity read between equal families. -/
theorem readHom_obj_id : (CellMap.readHom hX hX).obj (𝟙 X) = 𝟙 X' := by
  subst hX
  rfl

/-- A homotopy read between equal families. -/
theorem homotopy_readHom {e h : X ⟶ Y} (p : e ⟶ h) :
    PrOp.homotopy ((CellMap.readHom hX hY).map p) = PrOp.homotopy p := by
  subst hX hY
  rfl

/-- An idempotent isomorphism to an identity is trivial. -/
theorem comp_eq_eqToHom_of_idem {G G' : X ⟶ X} (hG : G = 𝟙 X) (s : G ⟶ G') (u : G' ⟶ 𝟙 X)
    (c : G' ⟶ G' ≫ G') (e : G = G ≫ G) (hs : eqToHom e ≫ hcomp s s = s ≫ c)
    (hu : ∀ x, cellApp c x ≫ (Hom.functor G').map (cellApp u x) = 𝟙 _) :
    s ≫ u = eqToHom hG := by
  subst hG
  refine cell_ext fun x => ?_
  have h₁ : cellApp s x ≫ cellApp s ((Hom.functor G').obj x) = cellApp s x ≫ cellApp c x := by
    refine Eq.trans ?_ (((congrArg (cellApp · x) hs)).trans (cellApp_comp s c x))
    refine Eq.symm ((cellApp_comp _ _ x).trans ((congrArg (· ≫ _) ((cellApp_eqToHom _ x).trans
      (eqToHom_refl _ rfl))).trans ((Category.id_comp _).trans (cellApp_hcomp' s s x))))
  have h₂ : cellApp u x ≫ cellApp s x =
      cellApp s ((Hom.functor G').obj x) ≫ (Hom.functor G').map (cellApp u x) :=
    s.1.hom.naturality (cellApp u x)
  have ht : (cellApp s x ≫ cellApp u x) ≫ cellApp s x ≫ cellApp u x =
      (cellApp s x ≫ cellApp u x) ≫ 𝟙 _ :=
    idem_eq h₁ h₂ (hu x)
  have : IsIso (cellApp s x ≫ cellApp u x) :=
    @IsIso.comp_isIso _ _ _ _ _ _ _ (inferInstanceAs (IsIso (s.1.hom.app x)))
      (inferInstanceAs (IsIso (u.1.hom.app x)))
  refine (cellApp_comp s u x).trans ?_
  exact ((cancel_epi _).1 ht).trans ((cellApp_eqToHom rfl x).trans (eqToHom_refl _ rfl)).symm
where
  idem_eq {𝒞 : Type _} [Category 𝒞] {o p q : 𝒞} {sx : o ⟶ p} {sy : p ⟶ q} {ux : p ⟶ o}
      {cx : p ⟶ q} {Gu : q ⟶ p} (h₁ : sx ≫ sy = sx ≫ cx) (h₂ : ux ≫ sx = sy ≫ Gu)
      (hu : cx ≫ Gu = 𝟙 p) : (sx ≫ ux) ≫ sx ≫ ux = (sx ≫ ux) ≫ 𝟙 o := by
    rw [Category.assoc, reassoc_of% h₂, reassoc_of% h₁, reassoc_of% hu, Category.comp_id]

end Read

section Groupoid

variable {𝒞 : Type*} [Groupoid 𝒞] {o p q : 𝒞}

theorem groupoid_inv_eqToHom (h : o = p) : Groupoid.inv (eqToHom h.symm) = eqToHom h := by
  subst h
  simp [Groupoid.inv_eq_inv]

theorem inv_inv_comp (s : p ⟶ q) (t : o ⟶ p) :
    Groupoid.inv (s ≫ Groupoid.inv (t ≫ s)) = t := by
  simp [Groupoid.inv_eq_inv]

theorem inv_comp_of_square {r u : 𝒞} {vm : o ⟶ p} {sh : p ⟶ q} {se : o ⟶ r} {pm : r ⟶ q}
    (h : vm ≫ sh = se ≫ pm) {a'' : r ⟶ u} {t : 𝒞} {a : q ⟶ t} :
    Groupoid.inv (se ≫ a'') ≫ vm ≫ sh ≫ a = Groupoid.inv a'' ≫ pm ≫ a := by
  rw [reassoc_of% h]
  simp [Groupoid.inv_eq_inv]

end Groupoid

namespace CellMap

variable {k : Type w} [CommRing k] {K : SSet.{w + 2}} {D : CellMap k K}

theorem isTrivial_prescribed_of_eq {Std : Set D.Prescription} (hStd : D.IsConsistent Std)
    {a : K _⦋0⦌} {e : SSet.Edge a a} (he : e = SSet.Edge.id a) :
    (D.prescribed Std e).IsTrivial := by
  subst he
  exact isTrivial_prescribed_id hStd a

/-- The triangle of replacements whose second is trivial at an identity is a homotopy. -/
theorem triangle_replacementOfArr_id {a b : K _⦋0⦌} {e₀₁ e₀₂ : SSet.Edge a b}
    {e₁₂ : SSet.Edge b b} (t : SSet.Edge.CompStruct e₀₁ e₁₂ e₀₂) {r₁₂ : D.Replacement e₁₂}
    (hr : r₁₂.IsTrivial) {X Y X' Y' : PrOp.Fam.{w} k} {u uv : X ⟶ Y} {v : Y ⟶ Y}
    (hv : v = 𝟙 Y) {p : uv ⟶ u ≫ v} {q : uv ⟶ u} (hq : p = q ≫ eqToHom (by rw [hv]; rfl))
    (h : D.tri t = ⟨X, Y, Y, u, v, uv, p⟩)
    (h₀₁ : (⟨D.obj a, D.obj b, D.map e₀₁⟩ : Arr k) = ⟨X, Y, u⟩)
    (h₀₂ : (⟨D.obj a, D.obj b, D.map e₀₂⟩ : Arr k) = ⟨X, Y, uv⟩)
    (hX : X = X') (hY : Y = Y') {R T : X' ⟶ Y'}
    (θ : R ⟶ (CellMap.readHom hX hY).obj u) (θ'' : T ⟶ (CellMap.readHom hX hY).obj uv) :
    PrOp.triangle (replacementOfArr h₀₁ hX hY R θ).1 r₁₂.1
        ((replacementOfArr h₀₂ hX hY T θ'').2 ≫ D.cell t ≫
          hcomp (Groupoid.inv (replacementOfArr h₀₁ hX hY R θ).2) (Groupoid.inv r₁₂.2)) =
      PrOp.homotopy (θ'' ≫ (CellMap.readHom hX hY).map q ≫ Groupoid.inv θ) := by
  obtain ⟨v', r₂⟩ := r₁₂
  obtain ⟨hv', hr₂⟩ := hr
  dsimp only at hv' hr₂
  subst hv' hr₂
  cases h
  subst hX hY
  rw [hq]
  exact triangle_unit q θ θ'' hv
where
  triangle_unit {X Y : PrOp.Fam.{w} k} {u uv R T : X ⟶ Y} {v : Y ⟶ Y} (q : uv ⟶ u)
      (θ : R ⟶ u) (θ'' : T ⟶ uv) (hv : v = 𝟙 Y) :
      PrOp.triangle R v (θ'' ≫ (q ≫ eqToHom (by rw [hv]; rfl)) ≫
          hcomp (Groupoid.inv θ) (Groupoid.inv (eqToHom (rfl : v = v)))) =
        PrOp.homotopy (θ'' ≫ q ≫ Groupoid.inv θ) := by
    subst hv
    refine congrArg (PrOp.triangle R (𝟙 _)) (cell_ext fun x => ?_)
    simp [cellApp_comp, cellApp_hcomp', Groupoid.inv_eq_inv]
    refine Eq.trans ?_ ((cellApp_comp _ _ x).trans
      (congrArg (_ ≫ ·) (cellApp_comp _ _ x))).symm
    exact congrArg (fun z => cellApp θ'' x ≫ cellApp q x ≫ z)
      ((congrArg (· ≫ _) ((cellApp_eqToHom _ x).trans (eqToHom_refl _ rfl))).trans
        (Category.id_comp _))

end CellMap

namespace PiecesPseudo

open CellMap

variable {k : Type w} [CommRing k] {A : Bool → Pr.{w, w, w+1} k}
  (P : PiecesPseudo k coveringClass.{w + 1} markedPiece.{w + 1} A)
  (hV : P.toMarkedPseudo.HasMarkedProjections) {l m n : ℕ} {b : Fin l → Bool} {c : Fin m → Bool}
  {d : Fin n → Bool} {X Y : PrOp.Fam.{w} k}

/-- The agreement at an identity, followed by the comparison there, is trivial. -/
theorem selfCell_unit (c : Fin m → Bool) :
    P.selfCell cutsBySelf_markedCutting isSeparated_markedCutting
        (𝟙 (coveringClass.{w + 1}.pieces markedPiece c)) ≫ P.unit c =
      eqToHom ((congrArg (CellMap.readHom (P.obj_markedFam c) (P.obj_markedFam c)).obj
        (P.toMarkedPseudo.val_id (markedFam c))).trans (readHom_obj_id _)) := by
  let s := cutsBySelf_markedCutting.{w}
  let i := isSeparated_markedCutting.{w + 1}
  let f := 𝟙 (coveringClass.{w + 1}.pieces markedPiece c)
  have key : ∀ (h : coveringClass.{w + 1}.pieces markedPiece c ⟶
      coveringClass.pieces markedPiece c) (e : f ≫ f = h),
      (CellMap.readHom (P.obj_markedFam c) (P.obj_markedFam c)).map
          ((eqToHom (by rw [e]) : (P.toMarkedPseudo.val (markedFam c) (markedFam c)).obj ⟨h⟩ ⟶
              (P.toMarkedPseudo.val (markedFam c) (markedFam c)).obj ⟨f ≫ f⟩) ≫
            P.toMarkedPseudo.comp (X := markedFam c) (Y := markedFam c) (Z := markedFam c) f f) ≫
        eqToHom (CellMap.readHom_comp _ (P.obj_markedFam c) _ _ _) ≫
          hcomp (P.selfCell s i f) (P.selfCell s i f) =
      P.selfCell s i h ≫ P.comp f f h e := by
    rintro h rfl
    exact (congrArg (fun z => (CellMap.readHom (P.obj_markedFam c) (P.obj_markedFam c)).map z ≫ _)
      (Category.id_comp _)).trans (P.selfCell_comp s i f f)
  have h := key f (Category.id_comp f)
  rw [P.toMarkedPseudo.comp_id_left, eqToHom_trans, eqToHom_map,
    eqToHom_trans_assoc] at h
  exact comp_eq_eqToHom_of_idem _ _ _ (P.comp f f f (Category.id_comp f)) _ h
    fun x => P.unit_comp f x

/-- The trivial prescription at an identity is the one by the comparison of the data there. -/
theorem prescribed_id {Std : Set (FamPseudoOn.markedMap hV).Prescription}
    (hStd : (FamPseudoOn.markedMap hV).IsConsistent Std) (c : Fin m → Bool) :
    (FamPseudoOn.markedMap hV).prescribed Std
        (piecesEdge (𝟙 (coveringClass.{w + 1}.pieces markedPiece c))) =
      P.replacement hV rfl rfl (𝟙 _) (𝟙 (piecesValue A c)) (P.unit c) := by
  have he : piecesEdge (𝟙 (coveringClass.{w + 1}.pieces markedPiece c)) =
      SSet.Edge.id (piecesVertex c) :=
    SSet.Edge.ext (Subtype.ext ((congrArg OperadicNerve.edge
      (coveringPart.{w}.toFam.map_id (wideObj (markedFam c)).1)).trans
        (edge_id (coveringPart.{w}.toFam.obj (wideObj (markedFam c)).1))))
  have ht : ((FamPseudoOn.markedMap hV).prescribed Std
      (piecesEdge (𝟙 (coveringClass.{w + 1}.pieces markedPiece c)))).IsTrivial :=
    isTrivial_prescribed_of_eq hStd he
  revert ht
  generalize (FamPseudoOn.markedMap hV).prescribed Std
    (piecesEdge (𝟙 (coveringClass.{w + 1}.pieces markedPiece c))) = r
  intro ht
  exact trivial_eq_replacementOfArr _ _ _ _ ht _ _ _
    (congrArg (CellMap.readHom (P.obj_markedFam c) (P.obj_markedFam c)).obj
      (P.toMarkedPseudo.val_id (markedFam c)) |>.trans (readHom_obj_id _) |>.symm)
    ((groupoid_inv_eqToHom _).symm.trans (congrArg Groupoid.inv (P.selfCell_unit c).symm))
where
  trivial_eq_replacementOfArr {K : SSet.{w + 2}} {D : CellMap k K} {a : K _⦋0⦌}
      {e : SSet.Edge a a} (X X' : PrOp.Fam.{w} k) (u : X ⟶ X)
      (r : D.Replacement e) (hr : r.IsTrivial)
      (h : (⟨D.obj a, D.obj a, D.map e⟩ : Arr k) = ⟨X, X, u⟩) (hX : X = X') (R : X' ⟶ X')
      {θ : R ⟶ (CellMap.readHom hX hX).obj u} (hR : R = (CellMap.readHom hX hX).obj u)
      (hθ : eqToHom hR = θ) :
      r = CellMap.replacementOfArr h hX hX R θ := by
    cases h
    subst hX hθ hR
    obtain ⟨v, r₂⟩ := r
    obtain ⟨hv, hr₂⟩ := hr
    dsimp only at hv hr₂
    subst hv hr₂
    rfl

/-- Every replacement at a morphism of families of planes is one by a morphism read there. -/
theorem exists_replacement
    {f : coveringClass.{w + 1}.pieces markedPiece c ⟶ coveringClass.pieces markedPiece d}
    (r : (FamPseudoOn.markedMap hV).Replacement (piecesEdge f)) :
    ∃ (R : piecesValue A c ⟶ piecesValue A d) (a : (P.val c d).obj ⟨f⟩ ⟶ R),
      r = P.replacement hV rfl rfl f R a := by
  obtain ⟨R, θ, hr⟩ := exists_replacementOfArr (FamPseudoOn.arr_markedMap hV (X := markedFam c)
    (Y := markedFam d) f) ((P.obj_markedFam c).trans rfl) ((P.obj_markedFam d).trans rfl) r
  exact ⟨R, Groupoid.inv (θ ≫ P.selfCell cutsBySelf_markedCutting isSeparated_markedCutting f),
    hr.trans (congrArg (replacementOfArr _ _ _ R) (inv_inv_comp _ _).symm)⟩
where
  exists_replacementOfArr {K : SSet.{w + 2}} {D : CellMap k K} {a b : K _⦋0⦌}
      {e : SSet.Edge a b} {X Y X' Y' : PrOp.Fam.{w} k} {u : X ⟶ Y}
      (h : (⟨D.obj a, D.obj b, D.map e⟩ : Arr k) = ⟨X, Y, u⟩) (hX : X = X') (hY : Y = Y')
      (r : D.Replacement e) : ∃ (R : X' ⟶ Y') (θ : R ⟶ (CellMap.readHom hX hY).obj u),
        r = CellMap.replacementOfArr h hX hY R θ := by
    cases h
    subst hX hY
    exact ⟨r.1, r.2, rfl⟩

/-- The map gauged by two prescriptions at a homotopy. -/
theorem gauged_app_partHomotopy {Std : Set (FamPseudoOn.markedMap hV).Prescription}
    (hStd : (FamPseudoOn.markedMap hV).IsConsistent Std)
    (hX : piecesValue A c = X) (hY : piecesValue A d = Y)
    {e h : coveringClass.{w + 1}.pieces markedPiece c ⟶ coveringClass.pieces markedPiece d}
    (γ : Path e h) {R T : X ⟶ Y} {a : (CellMap.readHom hX hY).obj ((P.val c d).obj ⟨h⟩) ⟶ R}
    {a'' : (CellMap.readHom hX hY).obj ((P.val c d).obj ⟨e⟩) ⟶ T}
    (h₁ : (FamPseudoOn.markedMap hV).prescribed Std (piecesEdge h) =
      P.replacement hV hX hY h R a)
    (h₂ : (FamPseudoOn.markedMap hV).prescribed Std (piecesEdge e) =
      P.replacement hV hX hY e T a'') :
    ((FamPseudoOn.markedMap hV).gauged hStd).toHom.app (op ⦋2⦌)
        (partTriangle (P := coveringPart.{w}) (X := wideObj (markedFam c))
          (Y := wideObj (markedFam d)) (Z := wideObj (markedFam d)) h (𝟙 _)
          (γ.cast rfl (Category.comp_id h))).simplex =
      PrOp.homotopy (Groupoid.inv a'' ≫
        (CellMap.readHom hX hY).map ((P.val c d).map (X := ⟨e⟩) (Y := ⟨h⟩)
          (Path.Homotopic.Quotient.mk γ)) ≫ a) := by
  subst hX hY
  refine (gauged_app_triangle_of_prescribed hStd _ h₁ rfl h₂).trans ?_
  have he : piecesEdge (𝟙 (coveringClass.{w + 1}.pieces markedPiece d)) =
      SSet.Edge.id (piecesVertex d) :=
    SSet.Edge.ext (Subtype.ext ((congrArg OperadicNerve.edge
      (coveringPart.{w}.toFam.map_id (wideObj (markedFam d)).1)).trans
        (edge_id (coveringPart.{w}.toFam.obj (wideObj (markedFam d)).1))))
  let W := P.toMarkedPseudo
  let q : (W.val (markedFam c) (markedFam d)).obj ⟨e⟩ ⟶
      (W.val (markedFam c) (markedFam d)).obj ⟨h⟩ :=
    (W.val (markedFam c) (markedFam d)).map (X := ⟨e⟩) (Y := ⟨h⟩)
      (Path.Homotopic.Quotient.mk γ)
  have hq : W.triangleCell (X := markedFam c) (Y := markedFam d) (Z := markedFam d) (f := h)
      (g := 𝟙 _) (Path.Homotopic.Quotient.mk (γ.cast rfl (Category.comp_id h))) =
        q ≫ eqToHom (by rw [W.val_id]; rfl) := by
    rw [FamPseudoOn.triangleCell, W.comp_id_right, Path.Homotopic.Quotient.mk_cast,
      W.val_map_cast (X := markedFam c) (Y := markedFam d)]
    simp [q]
  refine (CellMap.triangle_replacementOfArr_id (D := FamPseudoOn.markedMap hV) _
    (isTrivial_prescribed_of_eq hStd he) (W.val_id (markedFam d)) hq
    (FamPseudoOn.tri_markedMap hV (X := markedFam c) (Y := markedFam d) (Z := markedFam d) h (𝟙 _)
      (γ.cast rfl (Category.comp_id h)))
    (FamPseudoOn.arr_markedMap hV (X := markedFam c) (Y := markedFam d) h)
    (FamPseudoOn.arr_markedMap hV (X := markedFam c) (Y := markedFam d) e)
    ((P.obj_markedFam c).trans rfl) ((P.obj_markedFam d).trans rfl)
    (P.agreeTheta rfl rfl h a) (P.agreeTheta rfl rfl e a'')).trans ?_
  refine congrArg PrOp.homotopy ?_
  let s := cutsBySelf_markedCutting.{w}
  let i := isSeparated_markedCutting.{w + 1}
  change Groupoid.inv (P.selfCell s i e ≫ a'') ≫ _ ≫
    Groupoid.inv (Groupoid.inv (P.selfCell s i h ≫ a)) = _
  rw [inv_inv']
  exact inv_comp_of_square (P.selfCell_natural s i (Path.Homotopic.Quotient.mk γ))

end PiecesPseudo

end FactorizationHomology.Bridge

end
