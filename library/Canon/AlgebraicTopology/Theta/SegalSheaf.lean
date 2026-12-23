import Canon.AlgebraicTopology.Theta.Basic
import Canon.AlgebraicTopology.HomotopyLimit.Pullback
import Canon.Topology.Category.DeltaGenerated
import Canon.CategoryTheory.Localization.Hammock

universe u

open CategoryTheory Limits Opposite Simplicial unitInterval

namespace CategoryTheory.Theta

variable {n : ℕ}

/-- The comparison `F(T₄) → F(T₂) ×ʰ_{F(T₁)} F(T₃)` of a presheaf `F` of spaces on a square
`T₁ → T₂, T₃ → T₄` of `Θ_n`, with constant paths.
See more: Ayala–Francis, The cobordism hypothesis, Definition 2.16, p. 12.
Catalogue: qt-def-segal-sheaf. -/
def homotopyPullbackComparison (F : (Theta n)ᵒᵖ ⥤ TopCat.{u}) (sq : Square (Theta n)) :
    C(F.obj (op sq.X₄),
      ContinuousMap.HomotopyPullback (F.map sq.f₁₂.op).hom (F.map sq.f₁₃.op).hom) where
  toFun x := ⟨(ContinuousMap.const I (F.map sq.f₁₂.op (F.map sq.f₂₄.op x)), F.map sq.f₂₄.op x,
    F.map sq.f₃₄.op x), rfl, by
      change (F.map sq.f₂₄.op ≫ F.map sq.f₁₂.op) x = (F.map sq.f₃₄.op ≫ F.map sq.f₁₃.op) x
      rw [← F.map_comp, ← F.map_comp, ← op_comp, ← op_comp, sq.fac]⟩
  continuous_toFun := Continuous.subtype_mk ((ContinuousMap.continuous_const'.comp
    ((F.map sq.f₁₂.op).hom.continuous.comp (F.map sq.f₂₄.op).hom.continuous)).prodMk
    ((F.map sq.f₂₄.op).hom.continuous.prodMk (F.map sq.f₃₄.op).hom.continuous)) _

/-- A Segal sheaf on `Θ_n`: a presheaf of spaces carrying the opposite of every Segal covering
diagram (inert pushout square) to a homotopy pullback square.
See more: Ayala–Francis, The cobordism hypothesis, Definition 2.16, p. 12.
Catalogue: qt-def-segal-sheaf. -/
def IsSegalSheaf (F : (Theta n)ᵒᵖ ⥤ TopCat.{u}) : Prop :=
  ∀ sq : Square (Theta n), Theta.IsSegalCovering sq →
    DeltaGenerated.weakHomotopyEquivalences
      (TopCat.toDeltaGenerated.map (TopCat.ofHom (homotopyPullbackComparison F sq)))

/-- The homotopy limit of a presheaf `F` of spaces over a univalence shape placed in `Θ_n` by `G`:
one point over each right vertex of the shape and one path over each left vertex, running between
the images of its two neighbouring points. It is an auxiliary model, since the source asks only
for a limit diagram of spaces. The shape is that of `SimplexCategory.univalenceDiagram`.
See more: Ayala–Francis, The cobordism hypothesis, Definition 2.16, p. 12 (auxiliary; the printed
notion is `IsUnivalentSegalSheaf`).
Catalogue: qt-def-univalent-segal-sheaf. -/
abbrev UnivalenceLimit (F : (Theta n)ᵒᵖ ⥤ TopCat.{u})
    (G : WithTerminal (WalkingMultispan Theta.univalenceShape) ⥤ Theta n) : Type u :=
  {x : (∀ r : Option Bool, F.obj (op (G.obj (.of (.right r))))) ×
      (∀ b : Bool, C(I, F.obj (op (G.obj (.of (.left b)))))) //
    ∀ b, x.2 b 0 = F.map (G.map (WithTerminal.incl.map (WalkingMultispan.Hom.fst b))).op
        (x.1 (Theta.univalenceShape.fst b)) ∧
      x.2 b 1 = F.map (G.map (WithTerminal.incl.map (WalkingMultispan.Hom.snd b))).op
        (x.1 (Theta.univalenceShape.snd b))}

/-- The comparison `F(G ⋆) → holim F ∘ Gᵒᵖ` from the value at the cone point, constant paths.
Auxiliary; Definition 2.16 does not print this map.
See more: Ayala–Francis, The cobordism hypothesis, Definition 2.16, p. 12.
Catalogue: qt-def-univalent-segal-sheaf. -/
def univalenceComparison (F : (Theta n)ᵒᵖ ⥤ TopCat.{u})
    (G : WithTerminal (WalkingMultispan Theta.univalenceShape) ⥤ Theta n) :
    C(F.obj (op (G.obj .star)), UnivalenceLimit F G) where
  toFun z := ⟨(fun r => F.map (G.map (WithTerminal.homFrom (.right r))).op z, fun b =>
      ContinuousMap.const I (F.map (G.map (WithTerminal.incl.map (WalkingMultispan.Hom.fst b))).op
        (F.map (G.map (WithTerminal.homFrom (.right none))).op z))), fun b => by
    have key : ∀ (j j' : WalkingMultispan Theta.univalenceShape) (f : j ⟶ j'),
        F.map (G.map (WithTerminal.incl.map f)).op (F.map (G.map (WithTerminal.homFrom j')).op z) =
          F.map (G.map (WithTerminal.homFrom j)).op z := fun j j' f => by
      rw [← ConcreteCategory.comp_apply, ← F.map_comp, ← op_comp, ← G.map_comp,
        Subsingleton.elim (WithTerminal.incl.map f ≫ WithTerminal.homFrom j')]
    exact ⟨rfl, (key _ _ _).trans (key _ _ _).symm⟩⟩
  continuous_toFun := Continuous.subtype_mk ((continuous_pi fun r =>
    (F.map (G.map (WithTerminal.homFrom (.right r))).op).hom.continuous).prodMk
    (continuous_pi fun b => ContinuousMap.continuous_const'.comp
      ((F.map _).hom.continuous.comp (F.map _).hom.continuous))) _

/-- A univalent Segal sheaf on `Θ_n`: a Segal sheaf carrying the opposite of every univalence
diagram to a homotopy limit diagram. A predicate on strict `TopCat`-valued presheaves; 'limit
diagram' is read through the homotopy limit `UnivalenceLimit`.
See more: Ayala–Francis, The cobordism hypothesis, Definition 2.16, p. 12.
Catalogue: qt-def-univalent-segal-sheaf. -/
def IsUnivalentSegalSheaf (F : (Theta n)ᵒᵖ ⥤ TopCat.{u}) : Prop :=
  IsSegalSheaf F ∧ ∀ G, Theta.IsUnivalenceDiagram n G →
    DeltaGenerated.weakHomotopyEquivalences
      (TopCat.toDeltaGenerated.map (TopCat.ofHom (univalenceComparison F G)))

variable (n) in
/-- The objects of `Catn := Shvᵘⁿᵛ(Θ_n)`, the (∞,n)-categories in Rezk's model: univalent Segal
sheaves on `Θ_n` (`n = 1`: the objects of the ∞-category `Cat` of ∞-categories), as the full
subcategory of strict presheaves of spaces. This strict 1-category is not the ∞-category `Catn`
of the print, which is meant as its localisation at the levelwise weak equivalences: `Catn`.
See more: Ayala–Francis, The cobordism hypothesis, Definition 2.16, p. 12.
See more: Ayala–Francis, The cobordism hypothesis, §1.1, unnumbered (notation list, items 'Cat' and
'Catn'), p. 5.
Catalogue: qt-def-n-category-rezk-s-model-via-n. -/
abbrev UnivalentSegalSheaf := ObjectProperty.FullSubcategory (IsUnivalentSegalSheaf.{u} (n := n))

/-- The discrete space on a set, lifted to universe `u`: the functor by which hom-sets of `Θ_n`
(representables and cell boundaries) become presheaves of spaces.
See more: Ayala–Francis, The cobordism hypothesis, §1.1, unnumbered (notation list, item 'Θn'), p. 5.
Catalogue: qt-not-joyal-s-theta-category. -/
abbrev discreteULift : Type ⥤ TopCat.{u} :=
  uliftFunctor.{u} ⋙ TopCat.discrete

/-- The `k`-cell `c_k` as a presheaf of spaces on `Θ_n`: the presheaf of discrete spaces
represented by the object `c_k` of `Θ_n` (`Theta.cell`). Natural transformations from it to a
presheaf of spaces `C` are the points of `C(c_k)`, the `k`-morphisms of `C`, and it is a
univalent Segal sheaf.
See more: Ayala–Francis, The cobordism hypothesis, §1.1, unnumbered (notation list, item 'ck'), p. 5.
Catalogue: qt-not-the-k-cell-ck. -/
abbrev cellPresheaf (n k : ℕ) (h : k ≤ n) : (Theta n)ᵒᵖ ⥤ TopCat.{u} :=
  yoneda.obj (Theta.cell n k h) ⋙ discreteULift

/-- The boundary `∂c_k ⊂ c_k` as a discrete presheaf (empty for `k = 0`): the maps to `c_k` that
factor through an object of dimension less than `k`. The spaces `C(∂c_i)` in the condition on
flagged categories are those of `cellBoundarySpace`.
See more: Ayala–Francis, The cobordism hypothesis, Definition 2.19, p. 12.
Catalogue: qt-def-flagged-n-category. -/
abbrev cellBoundaryPresheaf (n k : ℕ) (h : k ≤ n) : (Theta n)ᵒᵖ ⥤ TopCat.{u} :=
  (Theta.cellBoundary n k h).toFunctor ⋙ discreteULift

/-- The boundary inclusion `∂c_k → c_k`, a map of presheaves of discrete spaces. The spaces
`C(∂c_i)` in the condition on flagged categories are those of `cellBoundarySpace`.
See more: Ayala–Francis, The cobordism hypothesis, Definition 2.19, p. 12.
Catalogue: qt-def-flagged-n-category. -/
def cellBoundaryι (n k : ℕ) (h : k ≤ n) : cellBoundaryPresheaf.{u} n k h ⟶ cellPresheaf n k h :=
  Functor.whiskerRight (Theta.cellBoundary n k h).ι discreteULift

/-- The degeneracy `c_{i+1} → c_i` collapsing the top cell: `[1] → [0]` for `i = 0`, and the
suspension `[1](c_{i+1}) → [1](c_i)` of the lower degeneracy otherwise.
Auxiliary; Definition 2.19 prints no such map.
See more: Ayala–Francis, The cobordism hypothesis, Definition 2.19, p. 12.
Catalogue: qt-def-flagged-n-category. -/
def cellDegeneracy (n i : ℕ) (h : i + 1 ≤ n) :
    Theta.cell n (i + 1) h ⟶ Theta.cell n i (Nat.le_of_succ_le h) :=
  match n, i, h with
  | 0, _, h => absurd h (Nat.not_succ_le_zero _)
  | _ + 1, 0, _ => Quiver.Hom.op ⟨(SimplexCategory.isTerminalZero.from ⦋1⦌).op, fun j _ _ => by
      rcases j with ⟨x, hj⟩
      rcases x with _ | ⟨g, hg⟩
      · exact absurd rfl hj
      · exfalso
        obtain ⟨a, ha⟩ := hg 0
        obtain ⟨b, hb⟩ := hg 1
        have hab : a = b := Fin.ext (by
          have := a.isLt; have := b.isLt; simp only [SimplexCategory.len_mk] at *; omega)
        have : (0 : Fin 2) = 1 := by rw [← ha, ← hb, hab]
        exact absurd this (by decide)⟩
  | n + 1, i + 1, h => (Theta.suspend n).map (cellDegeneracy n i (Nat.le_of_succ_le_succ h))

/-- The cell face maps `s = cellFace n i h false` and `t = cellFace n i h true` from `c_i` to
`c_{i+1}`: the vertices `0` and `1` of `[1]` for `i = 0`, and the suspension
`[1](c_i) → [1](c_{i+1})` of the lower face otherwise.
See more: Ayala–Francis, The cobordism hypothesis, Terminology 2.23, p. 13.
Catalogue: qt-def-flagged-n-category. -/
def cellFace (n i : ℕ) (h : i + 1 ≤ n) (b : Bool) :
    Theta.cell n i (Nat.le_of_succ_le h) ⟶ Theta.cell n (i + 1) h :=
  match n, i, h with
  | 0, _, h => absurd h (Nat.not_succ_le_zero _)
  | _ + 1, 0, _ => Quiver.Hom.op
      ⟨(SimplexCategory.const ⦋0⦌ ⦋1⦌ (cond b 1 0)).op, fun _ j _ => by
        rcases j with ⟨x, hj⟩
        rcases x with _ | ⟨g, hg⟩
        · exact absurd rfl hj
        · exfalso
          obtain ⟨a₀, ha₀⟩ := hg 0
          obtain ⟨a₁, ha₁⟩ := hg 1
          have ha : a₀ = a₁ := Fin.ext (by
            have := a₀.isLt; have := a₁.isLt; simp only [SimplexCategory.len_mk] at *; omega)
          have : (0 : Fin 2) = 1 := by rw [← ha₀, ← ha₁, ha]
          exact absurd this (by decide)⟩
  | n + 1, i + 1, h => (Theta.suspend n).map (cellFace n i (Nat.le_of_succ_le_succ h) b)

/-- One step of the recursion defining `cellBoundarySpace`: a functor of the presheaf `C`, a map
to it from the evaluation at the `i`-cell, and the equality of the two composites of that map
with the source and target faces from the `(i+1)`-cells. Only the values of `cellBoundarySpace`
are meant as the spaces `C(∂c_i)`. -/
abbrev BoundaryRecursionStep (n i : ℕ) (h : i ≤ n) : Type (u + 1) :=
  Σ' (obj : ((Theta n)ᵒᵖ ⥤ TopCat.{u}) ⥤ TopCat.{u})
    (restrict : (evaluation (Theta n)ᵒᵖ TopCat.{u}).obj (op (Theta.cell n i h)) ⟶ obj),
    PLift (∀ h' : i + 1 ≤ n,
    (evaluation _ _).map (cellFace n i h' false).op ≫ restrict =
      (evaluation _ _).map (cellFace n i h' true).op ≫ restrict)

/-- The functor `C ↦ C(∂c_i)` of a recursion step. -/
abbrev BoundaryRecursionStep.obj {i : ℕ} {h : i ≤ n} (B : BoundaryRecursionStep.{u} n i h) :=
  B.1

/-- The restriction to the boundary of a recursion step. -/
abbrev BoundaryRecursionStep.restrict {i : ℕ} {h : i ≤ n}
    (B : BoundaryRecursionStep.{u} n i h) :=
  B.2.1

/-- The restrictions along the two faces agree. -/
theorem BoundaryRecursionStep.restrict_face {i : ℕ} {h : i ≤ n}
    (B : BoundaryRecursionStep.{u} n i h) (h' : i + 1 ≤ n) :
    (evaluation _ _).map (cellFace n i h' false).op ≫ B.restrict =
      (evaluation _ _).map (cellFace n i h' true).op ≫ B.restrict :=
  B.2.2.down h'

/-- `C(∂c_0) = ∗`, since `∂c_0 = ∅`.
See more: Ayala–Francis, The cobordism hypothesis, Terminology 2.23, p. 13.
Catalogue: qt-def-flagged-n-category. -/
def BoundaryRecursionStep.zero : BoundaryRecursionStep.{u} n 0 (Nat.zero_le n) :=
  ⟨(Functor.const _).obj (TopCat.of PUnit),
    { app := fun _ => TopCat.ofHom (ContinuousMap.const _ PUnit.unit) }, ⟨fun _ => rfl⟩⟩

/-- `C(∂c_{i+1}) = C(c_i) ×ʰ_{C(∂c_i)} C(c_i)` (AF diagram (1) read on mapping spaces), with
restriction `x ↦ (s^* x, t^* x)` joined by the constant path.
See more: Ayala–Francis, The cobordism hypothesis, Terminology 2.23, p. 13.
Catalogue: qt-def-flagged-n-category. -/
def BoundaryRecursionStep.succ {i : ℕ} {h : i ≤ n} (B : BoundaryRecursionStep.{u} n i h)
    (h' : i + 1 ≤ n) : BoundaryRecursionStep.{u} n (i + 1) h' :=
  ⟨
    { obj := fun F => TopCat.of (ContinuousMap.HomotopyPullback (B.restrict.app F).hom
        (B.restrict.app F).hom)
      map := fun {F G} α => TopCat.ofHom
        { toFun := fun x => ⟨((B.obj.map α).hom.comp x.1.1, α.app _ x.1.2.1, α.app _ x.1.2.2),
            by
              change B.obj.map α (x.1.1 0) = B.restrict.app G (α.app _ x.1.2.1)
              rw [x.2.1]
              exact (ConcreteCategory.congr_hom (B.restrict.naturality α) _).symm,
            by
              change B.obj.map α (x.1.1 1) = B.restrict.app G (α.app _ x.1.2.2)
              rw [x.2.2]
              exact (ConcreteCategory.congr_hom (B.restrict.naturality α) _).symm⟩
          continuous_toFun := Continuous.subtype_mk
            (((ContinuousMap.continuous_postcomp (B.obj.map α).hom).comp (continuous_fst.comp
              continuous_subtype_val)).prodMk
            (((α.app _).hom.continuous.comp (continuous_fst.comp (continuous_snd.comp
              continuous_subtype_val))).prodMk
            ((α.app _).hom.continuous.comp (continuous_snd.comp (continuous_snd.comp
              continuous_subtype_val))))) _ }
      map_id := fun F => by
        refine TopCat.hom_ext (ContinuousMap.ext fun x =>
          Subtype.ext (Prod.ext (ContinuousMap.ext fun t => ?_) rfl))
        change B.obj.map (𝟙 F) (x.1.1 t) = x.1.1 t
        rw [B.obj.map_id]; rfl
      map_comp := fun α β => by
        refine TopCat.hom_ext (ContinuousMap.ext fun x =>
          Subtype.ext (Prod.ext (ContinuousMap.ext fun t => ?_) rfl))
        change B.obj.map (α ≫ β) (x.1.1 t) = B.obj.map β (B.obj.map α (x.1.1 t))
        rw [B.obj.map_comp]; rfl },
    { app := fun F => TopCat.ofHom
        { toFun := fun x => ⟨(ContinuousMap.const I
              (B.restrict.app F (F.map (cellFace n i h' false).op x)),
            F.map (cellFace n i h' false).op x, F.map (cellFace n i h' true).op x), rfl,
            ConcreteCategory.congr_hom (NatTrans.congr_app (B.restrict_face h') F) x⟩
          continuous_toFun := Continuous.subtype_mk
            ((ContinuousMap.continuous_const'.comp ((B.restrict.app F).hom.continuous.comp
              (F.map _).hom.continuous)).prodMk
            ((F.map _).hom.continuous.prodMk (F.map _).hom.continuous)) _ }
      naturality := fun F G α => by
        refine TopCat.hom_ext (ContinuousMap.ext fun x =>
          Subtype.ext (Prod.ext (ContinuousMap.ext fun _ => ?_) (Prod.ext ?_ ?_)))
        · change B.restrict.app G (G.map _ (α.app _ x)) =
            B.obj.map α (B.restrict.app F (F.map _ x))
          exact (congrArg (fun y => B.restrict.app G y)
            (ConcreteCategory.congr_hom (α.naturality _) x).symm).trans
            (ConcreteCategory.congr_hom (B.restrict.naturality α) _)
        · exact (ConcreteCategory.congr_hom (α.naturality _) x).symm
        · exact (ConcreteCategory.congr_hom (α.naturality _) x).symm }, ⟨fun h'' => by
    have hE : IsEmpty (SimplexCategory.intervalModBoundary.obj (op ⦋0⦌)).obj.Nonbase := by
      refine ⟨fun ⟨x, hx⟩ => ?_⟩
      rcases x with _ | ⟨g, hg⟩
      · exact hx rfl
      · obtain ⟨a₀, ha₀⟩ := hg 0
        obtain ⟨a₁, ha₁⟩ := hg 1
        have ha : a₀ = a₁ := Fin.ext (by
          have := a₀.isLt; have := a₁.isLt; simp only [SimplexCategory.len_mk] at *; omega)
        have : (0 : Fin 2) = 1 := by rw [← ha₀, ← ha₁, ha]
        exact absurd this (by decide)
    have glob : ∀ (m j : ℕ) (hm : j + 2 ≤ m) (b b' b'' : Bool),
        cellFace m j (Nat.le_of_succ_le hm) b ≫ cellFace m (j + 1) hm b' =
          cellFace m j (Nat.le_of_succ_le hm) b ≫ cellFace m (j + 1) hm b'' := by
      intro m
      induction m with
      | zero => intro j hm; omega
      | succ m ih =>
        intro j hm b b' b''
        cases m with
        | zero => omega
        | succ m =>
          cases j with
          | zero => exact Quiver.Hom.unop_inj (Wreath.Hom.ext' rfl fun _ k _ _ => (hE.false k).elim)
          | succ j =>
            change (Theta.suspend (m + 1)).map _ ≫ (Theta.suspend (m + 1)).map _ =
              (Theta.suspend (m + 1)).map _ ≫ (Theta.suspend (m + 1)).map _
            rw [← Functor.map_comp, ← Functor.map_comp,
              ih j (Nat.le_of_succ_le_succ hm) b b' b'']
    have e : ∀ (F : (Theta n)ᵒᵖ ⥤ TopCat.{u}) (b b' : Bool) (x), F.map (cellFace n i h' b).op
        (F.map (cellFace n (i + 1) h'' b').op x) =
          F.map ((cellFace n i h' b ≫ cellFace n (i + 1) h'' b').op) x := fun F _ _ x => by
      rw [op_comp, F.map_comp]; rfl
    refine NatTrans.ext (funext fun F => TopCat.hom_ext (ContinuousMap.ext fun x =>
      Subtype.ext (Prod.ext (ContinuousMap.ext fun _ => ?_) (Prod.ext ?_ ?_))))
    · change B.restrict.app F (F.map _ (F.map _ x)) = B.restrict.app F (F.map _ (F.map _ x))
      rw [e, e, glob n i h'' false false true]
    · change F.map _ (F.map _ x) = F.map _ (F.map _ x)
      rw [e, e, glob n i h'' false false true]
    · change F.map _ (F.map _ x) = F.map _ (F.map _ x)
      rw [e, e, glob n i h'' true false true]⟩⟩

variable (n) in
/-- The mapping spaces `C(∂c_i)`, defined by the recursion that the pullback square of
Terminology 2.23 gives: `C(∂c_0) = ∗` and `C(∂c_{i+1}) = C(c_i) ×ʰ_{C(∂c_i)} C(c_i)`, a homotopy
pullback along the restriction `C(c_i) → C(∂c_i)` on both sides. A boundary of an `(i+1)`-cell is
a source and a target `i`-cell with a path between their boundaries.
See more: Ayala–Francis, The cobordism hypothesis, Terminology 2.23, p. 13.
Catalogue: qt-def-flagged-n-category. -/
def cellBoundarySpace : (i : ℕ) → (h : i ≤ n) → BoundaryRecursionStep.{u} n i h
  | 0, _ => BoundaryRecursionStep.zero
  | i + 1, h => (cellBoundarySpace i (Nat.le_of_succ_le h)).succ h

/-- The comparison `C_j(c_i) → C_j(∂c_i) ×ʰ_{C_k(∂c_i)} C_k(c_i)` of `α : C_j → C_k`, with
constant paths.
Auxiliary; Definition 2.19 prints no such map.
See more: Ayala–Francis, The cobordism hypothesis, Definition 2.19, p. 12.
Catalogue: qt-def-flagged-n-category. -/
def cellLiftComparison {F G : (Theta n)ᵒᵖ ⥤ TopCat.{u}} (α : F ⟶ G) (i : ℕ) (h : i ≤ n) :
    C(F.obj (op (Theta.cell n i h)), ContinuousMap.HomotopyPullback
      ((cellBoundarySpace n i h).obj.map α).hom
      ((cellBoundarySpace n i h).restrict.app G).hom) where
  toFun x := ⟨(ContinuousMap.const I ((cellBoundarySpace n i h).obj.map α
      ((cellBoundarySpace n i h).restrict.app F x)),
    (cellBoundarySpace n i h).restrict.app F x, α.app _ x), rfl,
    (congrArg (fun f => f x) ((cellBoundarySpace n i h).restrict.naturality α)).symm⟩
  continuous_toFun := Continuous.subtype_mk
    ((ContinuousMap.continuous_const'.comp
      (((cellBoundarySpace n i h).obj.map α).hom.continuous.comp
        ((cellBoundarySpace n i h).restrict.app F).hom.continuous)).prodMk
    (((cellBoundarySpace n i h).restrict.app F).hom.continuous.prodMk (α.app _).hom.continuous)) _

/-- A map of spaces is `π₀`-surjective: after Delta-generated coreflection, every path component
of the target meets the image.
Auxiliary; Definition 2.19 does not print this.
See more: Ayala–Francis, The cobordism hypothesis, Definition 2.19, p. 12.
Catalogue: qt-def-flagged-n-category. -/
def IsPiZeroSurjective {X Y : TopCat.{u}} (f : X ⟶ Y) : Prop :=
  Function.Surjective (ZerothHomotopy.lift (ZerothHomotopy.mk ∘
    (TopCat.toDeltaGenerated.map f).hom.hom)
    fun _ _ p => ZerothHomotopy.sound (p.map (TopCat.toDeltaGenerated.map f).hom.hom.continuous))

variable (n) in
/-- Levelwise weak homotopy equivalences of presheaves of spaces on `Θ_n`.
Auxiliary; Definition 2.19 prints no such class.
See more: Ayala–Francis, The cobordism hypothesis, Definition 2.19, p. 12.
Catalogue: qt-def-flagged-n-category. -/
abbrev levelwiseWeakEquivalences : MorphismProperty ((Theta n)ᵒᵖ ⥤ TopCat.{u}) :=
  (DeltaGenerated.weakHomotopyEquivalences.inverseImage TopCat.toDeltaGenerated).functorCategory _

/-- Identities are levelwise weak homotopy equivalences (on `π₀` and on every `πₖ` the induced
map is the identity).

See more: Ayala–Francis, The cobordism hypothesis, Definition 2.16, p. 12 (auxiliary; the printed
notion is `inftyNCat`).
Catalogue: qt-def-n-category-rezk-s-model-via-n. -/
theorem levelwiseWeakEquivalences_containsIdentities :
    (levelwiseWeakEquivalences.{u} n).ContainsIdentities := by
  refine ⟨fun F T => ?_⟩
  change DeltaGenerated.weakHomotopyEquivalences (TopCat.toDeltaGenerated.map (𝟙 (F.obj T)))
  rw [CategoryTheory.Functor.map_id]
  refine ⟨⟨fun a b hab => ?_, fun b => ⟨b, ?_⟩⟩, fun k x => ⟨fun a b hab => ?_, fun b => ⟨b, ?_⟩⟩⟩
  · obtain ⟨a, rfl⟩ := ZerothHomotopy.mk_surjective a
    obtain ⟨b, rfl⟩ := ZerothHomotopy.mk_surjective b
    exact hab
  · obtain ⟨b, rfl⟩ := ZerothHomotopy.mk_surjective b
    rfl
  · induction a using Quotient.inductionOn
    induction b using Quotient.inductionOn
    exact hab
  · induction b using Quotient.inductionOn
    rfl

/-- A flagged (∞,n)-category, as a strict sequence `C_0 → ⋯ → C_n` in `UnivalentSegalSheaf n`
(not in its localisation): (1) each `C_k` is an (∞,k)-category,
`C_k(c_i) → C_k(c_{i+1})` (degeneracy) a weak equivalence for `k ≤ i`; (2) for
`0 ≤ i ≤ j ≤ k ≤ n`, `C_j → C_k` is `(k−j)`-connective: every square `∂c_i → C_j`, `c_i → C_k`
over `C_j → C_k` in the print's Catn has a filler `c_i → C_j`, read here as: the comparison
`C_j(c_i) → C_j(∂c_i) ×ʰ_{C_k(∂c_i)} C_k(c_i)` of mapping spaces (`cellBoundarySpace`,
AF Terminology 2.23, p. 13) is `π₀`-surjective. The degeneracy test is this library's reading;
2.19 does not print it.
See more: Ayala–Francis, The cobordism hypothesis, Definition 2.19, p. 12.
Catalogue: qt-def-flagged-n-category. -/
def IsFlagged (C : Fin (n + 1) ⥤ UnivalentSegalSheaf.{u} n) : Prop :=
  (∀ (k : Fin (n + 1)) (i : ℕ) (h : i + 1 ≤ n), k.val ≤ i →
    DeltaGenerated.weakHomotopyEquivalences
      (TopCat.toDeltaGenerated.map ((C.obj k).obj.map (cellDegeneracy n i h).op))) ∧
  ∀ (i : ℕ) (j k : Fin (n + 1)) (hij : i ≤ j.val) (hjk : j ≤ k),
    IsPiZeroSurjective (TopCat.ofHom (cellLiftComparison (C.map (homOfLE hjk)).hom i
      (hij.trans (Nat.le_of_lt_succ j.isLt))))

end CategoryTheory.Theta
