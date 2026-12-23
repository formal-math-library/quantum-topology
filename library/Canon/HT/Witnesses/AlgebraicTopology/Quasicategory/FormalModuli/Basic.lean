import Canon.AlgebraicTopology.Quasicategory.FormalModuli.Basic
import Mathlib.Algebra.Category.ModuleCat.Basic

universe u

open CategoryTheory MonoidalCategory
  CartesianMonoidalCategory MonoidalClosed Limits
  Simplicial Opposite SimplicialCategory SSet

noncomputable section

namespace HT.Witnesses.AlgebraicTopology.Quasicategory.FormalModuli.Basic

/-- A natural transposition that makes `Z` the exponential `T^S`. -/
structure ExpData
    (Z S T : SSet.{u}) where
  /-- Transposition: maps into `Z` are the same as maps into `T` out of a product with `S`. -/
  Φ {W : SSet.{u}} :
    (W ⟶ Z) ≃ (S ⊗ W ⟶ T)
  nat {V W : SSet.{u}} (a : V ⟶ W) (b : W ⟶ Z) :
    Φ (a ≫ b) = S ◁ a ≫ Φ b

/-- Currying makes the internal hom `ihom S T` an exponential. -/
def expIhom (S T : SSet.{u}) :
    ExpData ((ihom S).obj T) S T where
  Φ := Equiv.mk uncurry curry curry_uncurry uncurry_curry
  nat a b := uncurry_natural_left a b

/-- So is the simplicial hom `sHom S T`. -/
def expSHom (S T : SSet.{u}) :
    ExpData (sHom S T) S T where
  Φ {W} := (Functor.functorHomEquiv S T W).trans (Functor.homObjEquiv S T W)
  nat _ _ := rfl

/-- A simplicial set `T` is *edge-separated* if maps into it are determined by their values on
edges. -/
def ESep (T : SSet.{u}) : Prop :=
  ∀ ⦃W : SSet.{u}⦄ (a b : W ⟶ T), (∀ w : W _⦋1⦌, a.app _ w = b.app _ w) → a = b

theorem esep_of_simplex
    {T : SSet.{u}}
    (sep : ∀ (m : ℕ) (x y : T _⦋m⦌),
      (∀ e : ⦋1⦌ ⟶ ⦋m⦌, T.map e.op x = T.map e.op y) → x = y) :
    ESep T := by
  intro W a b hab
  refine NatTrans.ext (funext fun ⟨⟨m⟩⟩ => ConcreteCategory.hom_ext _ _ fun w => ?_)
  refine sep m _ _ fun e => ?_
  rw [← NatTrans.naturality_apply, ← NatTrans.naturality_apply]
  exact hab _

/-- A simplex of a nerve is determined by its spine, so nerves are edge-separated. -/
theorem esep_nerve (C : Type u) [SmallCategory C] : ESep (nerve C) := by
  refine esep_of_simplex fun m x y hxy => ?_
  have hsrc (j : Fin (m + 1)) :
      SimplexCategory.const ⦋0⦌ ⦋m⦌ j = SimplexCategory.δ (1 : Fin 2) ≫
        SimplexCategory.const ⦋1⦌ ⦋m⦌ j := by
    ext r; fin_cases r; rfl
  let segal := Nerve.strictSegal C
  apply segal.spineInjective
  apply SSet.Path.ext
  · funext j
    show (nerve C).map (SimplexCategory.const ⦋0⦌ ⦋m⦌ j).op x =
      (nerve C).map (SimplexCategory.const ⦋0⦌ ⦋m⦌ j).op y
    rw [hsrc j, op_comp, Functor.map_comp_apply, Functor.map_comp_apply, hxy]
  · funext j
    exact hxy _

theorem esep_pullback {P R S : SSet.{u}}
    (a : P ⟶ S) (b : R ⟶ S)
    (hP : ESep P) (hR : ESep R) : ESep (pullback a b) := by
  intro W c d hcd
  refine pullback.hom_ext (hP _ _ fun w => ?_) (hR _ _ fun w => ?_)
  · exact congrArg ((pullback.fst a b).app _) (hcd w)
  · exact congrArg ((pullback.snd a b).app _) (hcd w)

theorem esep_tensor {P R : SSet.{u}}
    (hP : ESep P) (hR : ESep R) : ESep (P ⊗ R) := by
  intro W c d hcd
  refine CartesianMonoidalCategory.hom_ext _ _ (hP _ _ fun w => ?_) (hR _ _ fun w => ?_)
  · exact congrArg ((fst P R).app _) (hcd w)
  · exact congrArg ((snd P R).app _) (hcd w)

abbrev ι₁ : (Δ[1] : SSet.{u}) _⦋1⦌ :=
  yonedaEquiv (𝟙 Δ[1])

theorem yonedaEquiv_symm_app_ι₁
    {W : SSet.{u}} (w : W _⦋1⦌) :
    (SSet.yonedaEquiv.symm w).app _ ι₁ = w := by
  rw [← SSet.yonedaEquiv_comp, Category.id_comp, Equiv.apply_symm_apply]

theorem ExpData.Φ_app₁ {Z S T : SSet.{u}} (D : ExpData Z S T)
    {W : SSet.{u}} (h : W ⟶ Z) (s : S _⦋1⦌) (w : W _⦋1⦌) :
    (D.Φ h).app _ ((s, w) : (S ⊗ W) _⦋1⦌) =
      (D.Φ (SSet.yonedaEquiv.symm (h.app _ w))).app _
        ((s, ι₁) : (S ⊗ Δ[1]) _⦋1⦌) := by
  have hsplit : SSet.yonedaEquiv.symm (h.app _ w) = SSet.yonedaEquiv.symm w ≫ h := by
    refine SSet.yonedaEquiv.injective ?_
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  rw [hsplit, D.nat]
  exact congrArg (fun r : W _⦋1⦌ => (D.Φ h).app _ ((s, r) : (S ⊗ W) _⦋1⦌))
    (yonedaEquiv_symm_app_ι₁ w).symm

theorem ExpData.esep {Z S T : SSet.{u}}
    (D : ExpData Z S T) (hT : ESep T) : ESep Z := by
  intro W a b hab
  refine D.Φ.injective (hT _ _ fun q => ?_)
  have onEdge := D.Φ_app₁ a q.1 q.2
  rw [hab q.2] at onEdge
  exact onEdge.trans (D.Φ_app₁ b q.1 q.2).symm

theorem esep_ihom
    (S : SSet.{u}) {T : SSet.{u}}
    (hT : ESep T) : ESep ((ihom S).obj T) :=
  (expIhom S T).esep hT

theorem esep_sHom
    (S : SSet.{u}) {T : SSet.{u}}
    (hT : ESep T) : ESep (sHom S T) :=
  (expSHom S T).esep hT

variable {C : Type u}
  [SmallCategory C]

abbrev edgeOf {x y : C} (h : x ⟶ y) :
    (nerve C).Edge (nerveEquiv.symm x) (nerveEquiv.symm y) :=
  nerve.edgeMk h

theorem expSHom_evVertex {T W : SSet.{u}}
    (h : W ⟶ sHom Δ[1] T) (i : Fin 2) :
    (expSHom Δ[0] T).Φ (h ≫ T.evVertex i) =
      (const (stdSimplex.obj₀Equiv.symm i) ▷ W) ≫
        (expSHom Δ[1] T).Φ h := by
  ext m ⟨a, b⟩
  rfl

theorem expSHom_toEHom
    (T : SSet.{u}) :
    (expSHom Δ[0] T).Φ T.toEHomStdSimplexZero =
      snd _ _ := by
  simp only [toEHomStdSimplexZero, expSHom, Equiv.trans_apply, Equiv.apply_symm_apply]
  rfl

theorem uncurry_comp_map {S W P R : SSet.{u}}
    (h : W ⟶ (ihom S).obj P) (r : P ⟶ R) :
    (expIhom S R).Φ (h ≫ (ihom S).map r) =
      (expIhom S P).Φ h ≫ r :=
  uncurry_natural_right h r

/-- A `2`-simplex of a nerve is determined by its faces `d₂` and `d₀`. -/
theorem nerve_eq_of_δ
    {x y : (nerve C) _⦋2⦌}
    (front : (nerve C).δ 2 x = (nerve C).δ 2 y)
    (back : (nerve C).δ 0 x = (nerve C).δ 0 y) :
    x = y := by
  obtain ⟨_, _, _, a, b, rfl⟩ := ComposableArrows.mk₂_surjective x
  obtain ⟨_, _, _, a', b', rfl⟩ := ComposableArrows.mk₂_surjective y
  iterate 2 rw [nerve.δ₂_mk₂_eq] at front
  iterate 2 rw [nerve.δ₀_mk₂_eq] at back
  exact ComposableArrows.ext₂_of_arrow
    (congrArg (fun H : ComposableArrows C 1 => Arrow.mk (H.map' 0 1)) front)
    (congrArg (fun H : ComposableArrows C 1 => Arrow.mk (H.map' 0 1)) back)

theorem map_map_id
    {S : SSet.{u}} {i j : ℕ}
    (s : ⦋j⦌ ⟶ ⦋i⦌) (r : ⦋i⦌ ⟶ ⦋j⦌)
    (hsr : s ≫ r = 𝟙 _) (z : S _⦋j⦌) :
    S.map s.op (S.map r.op z) = z := by
  have hop : r.op ≫ s.op = 𝟙 _ := by
    rw [← op_comp, hsr, op_id]
  rw [← Functor.map_comp_apply, hop, Functor.map_id_apply]

theorem map_map_swap
    {S : SSet.{u}} {a b c d : ℕ}
    (f₁ : ⦋a⦌ ⟶ ⦋b⦌) (g₁ : ⦋b⦌ ⟶ ⦋d⦌)
    (f₂ : ⦋a⦌ ⟶ ⦋c⦌) (g₂ : ⦋c⦌ ⟶ ⦋d⦌)
    (sq : f₁ ≫ g₁ = f₂ ≫ g₂) (z : S _⦋d⦌) :
    S.map f₁.op (S.map g₁.op z) =
      S.map f₂.op (S.map g₂.op z) := by
  rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp, sq]

theorem δ_app {S T : SSet.{u}} (H : S ⟶ T)
    {n : ℕ} (j : Fin (n + 2)) (z : S _⦋n + 1⦌) :
    T.δ j (H.app _ z) = H.app _ (S.δ j z) := by
  have natural := NatTrans.naturality_apply H (SimplexCategory.δ j).op z
  exact natural.symm

/-- To compare two maps `Δ¹ × (S × Δ¹) ⟶ N C` it is enough to do so on the faces `{i} × S × Δ¹`
and `Δ¹ × S × {i}`, because an edge `(a, x, b)` is the composite of `(a, x, b₀)` and
`(a₁, x₁, b)`. -/
theorem nerve_hom_ext_faces {S : SSet.{u}}
    (F F' : (Δ[1] : SSet.{u}) ⊗ (S ⊗ Δ[1]) ⟶ nerve C)
    (hfirst : ∀ (i : (Δ[1] : SSet.{u}) _⦋0⦌) (x : S _⦋1⦌) (b : (Δ[1] : SSet.{u}) _⦋1⦌),
      F.app _ (((Δ[1] : SSet.{u}).σ 0 i, (x, b)) : ((Δ[1] : SSet.{u}) ⊗ (S ⊗ Δ[1])) _⦋1⦌) =
        F'.app _ ((Δ[1] : SSet.{u}).σ 0 i, (x, b)))
    (hlast : ∀ (a : (Δ[1] : SSet.{u}) _⦋1⦌) (x : S _⦋1⦌) (i : (Δ[1] : SSet.{u}) _⦋0⦌),
      F.app _ ((a, (x, (Δ[1] : SSet.{u}).σ 0 i)) : ((Δ[1] : SSet.{u}) ⊗ (S ⊗ Δ[1])) _⦋1⦌) =
        F'.app _ (a, (x, (Δ[1] : SSet.{u}).σ 0 i))) :
    F = F' := by
  -- cosimplicial identities: `cᵢⱼ` computes `δ i ≫ σ j`
  have c00 : SimplexCategory.δ (0 : Fin 3) ≫ SimplexCategory.σ (0 : Fin 2) = 𝟙 _ := by
    ext r; fin_cases r <;> rfl
  have c10 : SimplexCategory.δ (1 : Fin 3) ≫ SimplexCategory.σ (0 : Fin 2) = 𝟙 _ := by
    ext r; fin_cases r <;> rfl
  have c11 : SimplexCategory.δ (1 : Fin 3) ≫ SimplexCategory.σ (1 : Fin 2) = 𝟙 _ := by
    ext r; fin_cases r <;> rfl
  have c21 : SimplexCategory.δ (2 : Fin 3) ≫ SimplexCategory.σ (1 : Fin 2) = 𝟙 _ := by
    ext r; fin_cases r <;> rfl
  have c01 :
      SimplexCategory.δ (0 : Fin 3) ≫ SimplexCategory.σ (1 : Fin 2) =
        SimplexCategory.σ (0 : Fin 1) ≫
          SimplexCategory.δ (0 : Fin 2) := by
    ext r; fin_cases r <;> rfl
  have c20 :
      SimplexCategory.δ (2 : Fin 3) ≫ SimplexCategory.σ (0 : Fin 2) =
        SimplexCategory.σ (0 : Fin 1) ≫
          SimplexCategory.δ (1 : Fin 2) := by
    ext r; fin_cases r <;> rfl
  apply esep_nerve C
  rintro ⟨a, x, b⟩
  -- this `2`-simplex has `(a, x, b)` as its long edge
  let Q : ((Δ[1] : SSet.{u}) ⊗ (S ⊗ Δ[1])) _⦋2⦌ :=
    ((Δ[1] : SSet.{u}).σ 1 a, (S.σ 1 x, (Δ[1] : SSet.{u}).σ 0 b))
  have q0 : ((Δ[1] : SSet.{u}) ⊗ (S ⊗ Δ[1])).δ 0 Q =
      ((Δ[1] : SSet.{u}).σ 0 ((Δ[1] : SSet.{u}).δ 0 a), (S.σ 0 (S.δ 0 x), b)) :=
    Prod.ext (map_map_swap _ _ _ _ c01 a)
      (Prod.ext (map_map_swap _ _ _ _ c01 x) (map_map_id _ _ c00 b))
  have q1 : ((Δ[1] : SSet.{u}) ⊗ (S ⊗ Δ[1])).δ 1 Q = (a, (x, b)) :=
    Prod.ext (map_map_id _ _ c11 a) (Prod.ext (map_map_id _ _ c11 x) (map_map_id _ _ c10 b))
  have q2 : ((Δ[1] : SSet.{u}) ⊗ (S ⊗ Δ[1])).δ 2 Q =
      (a, (x, (Δ[1] : SSet.{u}).σ 0 ((Δ[1] : SSet.{u}).δ 1 b))) :=
    Prod.ext (map_map_id _ _ c21 a) (Prod.ext (map_map_id _ _ c21 x) (map_map_swap _ _ _ _ c20 b))
  have hQ : F.app _ Q = F'.app _ Q := by
    apply nerve_eq_of_δ
    · rw [δ_app, δ_app, q2]
      exact hlast _ _ _
    · rw [δ_app, δ_app, q0]
      exact hfirst _ _ _
  have diag := (δ_app F 1 Q).symm.trans ((congrArg ((nerve C).δ 1) hQ).trans (δ_app F' 1 Q))
  rwa [q1] at diag

section ConeSpace

variable {K : SSet.{u}}
  {p : K ⟶ nerve C}

theorem yonedaEquiv_symm_app_eq
    {S T : SSet.{u}} {n : ℕ}
    (h : S ⟶ T) (z : S _⦋n⦌) :
    SSet.yonedaEquiv.symm (h.app _ z) = SSet.yonedaEquiv.symm z ≫ h := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- The constant map `Δ[0] ⟶ S` at a vertex `z` sends every `1`-simplex to the degenerate edge
at `z`. -/
theorem const_app_one
    {S : SSet.{u}} (z : S _⦋0⦌)
    (r : (Δ[0] : SSet.{u}) _⦋1⦌) :
    (const (X := Δ[0]) z).app _ r = S.σ 0 z := by
  have only : ∀ a b : Fin 1, a = b := fun a b => Subsingleton.elim a b
  refine congrArg (fun q : ⦋1⦌ ⟶ ⦋0⦌ => S.map q.op z) ?_
  ext j
  exact congrArg Fin.val (only _ _)

/-- The legs `Δ¹ × (K × Δⁿ) ⟶ N C` of an `n`-simplex of the cone space, obtained by transposing.
The first factor `Δ¹` runs from the apex, at `0`, to the diagram, at `1`. -/
def simplexLegs {n : ℕ}
    (x : (coneSpace p) _⦋n⦌) : (Δ[1] : SSet.{u}) ⊗ (K ⊗ Δ[n]) ⟶ nerve C :=
  (expSHom Δ[1] (nerve C)).Φ
    ((expIhom K _).Φ
      (SSet.yonedaEquiv.symm
        ((pullback.fst _ _ : coneSpace p ⟶ _).app _ x)))

theorem simplexLegs_map {m n : ℕ}
    (r : ⦋m⦌ ⟶ ⦋n⦌) (x : (coneSpace p) _⦋n⦌) :
    simplexLegs ((coneSpace p).map r.op x) =
      (Δ[1] : SSet.{u}) ◁ (K ◁ SSet.stdSimplex.map r) ≫
        simplexLegs x := by
  unfold simplexLegs
  rw [← (expSHom Δ[1] _).nat,
    ← (expIhom K _).nat, SSet.yonedaEquiv_symm_naturality_left,
    NatTrans.naturality_apply]

theorem simplexLegs_cond {n : ℕ}
    (x : (coneSpace p) _⦋n⦌) :
    SSet.yonedaEquiv.symm
        ((pullback.fst _ _ : coneSpace p ⟶ _).app _ x) ≫
          lift ((ihom K).map ((nerve C).evVertex 0))
            ((ihom K).map ((nerve C).evVertex 1)) =
      SSet.yonedaEquiv.symm
        ((pullback.snd _ _ : coneSpace p ⟶ _).app _ x) ≫
          lift
            (curry (snd K (nerve C) ≫ (nerve C).toEHomStdSimplexZero))
            (const (diagramVertex
              (p ≫ (nerve C).toEHomStdSimplexZero))) := by
  rw [yonedaEquiv_symm_app_eq, Category.assoc, yonedaEquiv_symm_app_eq, Category.assoc,
    pullback.condition]

/-- The pullback condition describes the restriction of the legs to `{i} × K × Δⁿ`. -/
theorem simplexLegs_face {n : ℕ}
    (x : (coneSpace p) _⦋n⦌) (i : Fin 2) :
    (const (stdSimplex.obj₀Equiv.symm i :
        (Δ[1] : SSet.{u}) _⦋0⦌) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ▷ (K ⊗ Δ[n]) ≫
          simplexLegs x =
      (expSHom Δ[0] (nerve C)).Φ
        ((expIhom K _).Φ
          (SSet.yonedaEquiv.symm
              ((pullback.fst _ _ : coneSpace p ⟶ _).app _ x) ≫
            (ihom K).map ((nerve C).evVertex i))) := by
  rw [uncurry_comp_map,
    expSHom_evVertex]
  rfl

theorem simplexLegs_face_one {n : ℕ}
    (x y : (coneSpace p) _⦋n⦌) :
    (const (stdSimplex.obj₀Equiv.symm 1 :
        (Δ[1] : SSet.{u}) _⦋0⦌) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ▷ (K ⊗ Δ[n]) ≫
          simplexLegs x =
      (const (stdSimplex.obj₀Equiv.symm 1 :
        (Δ[1] : SSet.{u}) _⦋0⦌) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ▷ (K ⊗ Δ[n]) ≫
          simplexLegs y := by
  have hx := congrArg (· ≫ snd _ _) (simplexLegs_cond x)
  have hy := congrArg (· ≫ snd _ _) (simplexLegs_cond y)
  simp only [Category.assoc, lift_snd, comp_const] at hx hy
  rw [simplexLegs_face, simplexLegs_face, hx, hy]

theorem simplexLegs_face_zero {n : ℕ}
    (x y : (coneSpace p) _⦋n⦌)
    (apex : (pullback.snd _ _ : coneSpace p ⟶ _).app _ x =
      (pullback.snd _ _ : coneSpace p ⟶ _).app _ y) :
    (const (stdSimplex.obj₀Equiv.symm 0 :
        (Δ[1] : SSet.{u}) _⦋0⦌) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ▷ (K ⊗ Δ[n]) ≫
          simplexLegs x =
      (const (stdSimplex.obj₀Equiv.symm 0 :
        (Δ[1] : SSet.{u}) _⦋0⦌) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ▷ (K ⊗ Δ[n]) ≫
          simplexLegs y := by
  have hx := congrArg (· ≫ fst _ _) (simplexLegs_cond x)
  have hy := congrArg (· ≫ fst _ _) (simplexLegs_cond y)
  simp only [Category.assoc, lift_fst] at hx hy
  rw [simplexLegs_face, simplexLegs_face, hx, hy, apex]

/-- An edge `x ⟶ y` in the cone space of a diagram valued in a nerve is determined by the edge
it induces between the apexes. -/
theorem coneSpace_edge_ext
    {x y : (coneSpace p) _⦋0⦌}
    (f g : (coneSpace p).Edge x y)
    (apex :
      (pullback.snd _ _ : coneSpace p ⟶ _).app _ f.edge =
        (pullback.snd _ _ : coneSpace p ⟶ _).app _ g.edge) :
    f = g := by
  -- restriction to the two endpoints of the edge
  have ends (j : Fin 2) :
      (Δ[1] : SSet.{u}) ◁ K ◁ SSet.stdSimplex.map (SimplexCategory.δ j) ≫ simplexLegs f.edge =
        (Δ[1] : SSet.{u}) ◁ K ◁ SSet.stdSimplex.map (SimplexCategory.δ j) ≫
          simplexLegs g.edge := by
    rw [← simplexLegs_map (SimplexCategory.δ j), ← simplexLegs_map (SimplexCategory.δ j)]
    fin_cases j
    exacts [congrArg simplexLegs (f.tgt_eq.trans g.tgt_eq.symm),
      congrArg simplexLegs (f.src_eq.trans g.src_eq.symm)]
  -- restriction to the two ends of the cone direction
  have faces (j : Fin 2) :
      (const (stdSimplex.obj₀Equiv.symm j :
          (Δ[1] : SSet.{u}) _⦋0⦌) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ▷ (K ⊗ Δ[1]) ≫
            simplexLegs f.edge =
        (const (stdSimplex.obj₀Equiv.symm j :
          (Δ[1] : SSet.{u}) _⦋0⦌) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ▷ (K ⊗ Δ[1]) ≫
            simplexLegs g.edge := by
    fin_cases j
    exacts [simplexLegs_face_zero f.edge g.edge apex, simplexLegs_face_one f.edge g.edge]
  -- each vertex of the interval is a coface of the point
  have endpt (q : (Δ[1] : SSet.{u}) _⦋0⦌) : ∃ j : Fin 2,
      q = (SSet.stdSimplex.map (SimplexCategory.δ j)).app _
        (stdSimplex.obj₀Equiv.symm 0 : (Δ[0] : SSet.{u}) _⦋0⦌) := by
    rcases stdSimplex.obj₀Equiv.symm.surjective q with ⟨j, rfl⟩
    refine ⟨1 - j, ?_⟩
    refine stdSimplex.obj₀Equiv.injective ?_
    fin_cases j <;> rfl
  have legs : simplexLegs f.edge = simplexLegs g.edge := by
    refine nerve_hom_ext_faces _ _ (fun q s r => ?_) (fun r s q => ?_)
    · have pt : (Δ[0] : SSet.{u}) _⦋1⦌ := stdSimplex.const 0 0 _
      rw [← const_app_one q pt]
      rcases stdSimplex.obj₀Equiv.symm.surjective q with ⟨j, rfl⟩
      exact congrArg
        (fun H : (Δ[0] : SSet.{u}) ⊗ (K ⊗ Δ[1]) ⟶ nerve C =>
          H.app _ ((pt, (s, r)) : ((Δ[0] : SSet.{u}) ⊗ (K ⊗ Δ[1])) _⦋1⦌))
        (faces j)
    · obtain ⟨j, hj⟩ := endpt q
      have slide : ∃ o : (Δ[0] : SSet.{u}) _⦋1⦌,
          (Δ[1] : SSet.{u}).σ 0 q =
            (SSet.stdSimplex.map (SimplexCategory.δ j)).app _ o := by
        refine ⟨(Δ[0] : SSet.{u}).σ 0 (stdSimplex.obj₀Equiv.symm 0), ?_⟩
        rw [hj]
        exact (NatTrans.naturality_apply _ _ _).symm
      obtain ⟨o, ho⟩ := slide
      rw [ho]
      exact congrArg
        (fun H : (Δ[1] : SSet.{u}) ⊗ (K ⊗ Δ[0]) ⟶ nerve C =>
          H.app _ ((r, (s, o)) : ((Δ[1] : SSet.{u}) ⊗ (K ⊗ Δ[0])) _⦋1⦌))
        (ends j)
  apply Edge.ext
  refine SSet.yonedaEquiv.symm.injective ?_
  apply pullback.hom_ext
  · iterate 2 rw [← yonedaEquiv_symm_app_eq]
    exact (expIhom K _).Φ.injective <| (expSHom Δ[1] _).Φ.injective legs
  · iterate 2 rw [← yonedaEquiv_symm_app_eq]
    rw [apex]

theorem Φ_apex
    {W : SSet.{u}} (h : W ⟶ nerve C) :
    (expSHom Δ[0] (nerve C)).Φ
        ((expIhom K _).Φ
          (h ≫ curry (snd K (nerve C) ≫ (nerve C).toEHomStdSimplexZero))) =
      snd _ _ ≫ snd _ _ ≫ h := by
  have inner :
      uncurry (h ≫ curry (snd K (nerve C) ≫ (nerve C).toEHomStdSimplexZero)) =
        (snd K W ≫ h) ≫ (nerve C).toEHomStdSimplexZero := by
    rw [uncurry_natural_left, uncurry_curry, Category.assoc, whiskerLeft_snd_assoc]
  have outer :
      (expSHom Δ[0] (nerve C)).Φ ((snd K W ≫ h) ≫ (nerve C).toEHomStdSimplexZero) =
        snd _ _ ≫ snd K W ≫ h := by
    rw [(expSHom _ _).nat, expSHom_toEHom,
      whiskerLeft_snd]
  exact (congrArg
    (fun r : K ⊗ W ⟶ sHom Δ[0] (nerve C) => (expSHom Δ[0] (nerve C)).Φ r) inner).trans outer

/-- Restricted to the end `0` of the cone direction, the legs take the constant value given by
the apex. -/
theorem simplexLegs_face_zero_eq
    {n : ℕ}
    (x : (coneSpace p) _⦋n⦌) :
    (const (stdSimplex.obj₀Equiv.symm 0 :
        (Δ[1] : SSet.{u}) _⦋0⦌) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ▷ (K ⊗ Δ[n]) ≫
          simplexLegs x =
      snd _ _ ≫ snd _ _ ≫ SSet.yonedaEquiv.symm
        ((pullback.snd _ _ : coneSpace p ⟶ _).app _ x) := by
  have atApex := congrArg (· ≫ fst _ _) (simplexLegs_cond x)
  simp only [Category.assoc, lift_fst] at atApex
  rw [simplexLegs_face, atApex]
  exact Φ_apex _

theorem Φ_const_diagramVertex
    {W : SSet.{u}} :
    (expSHom Δ[0] (nerve C)).Φ
        ((expIhom K _).Φ
          (const (diagramVertex
            (p ≫ (nerve C).toEHomStdSimplexZero)) : W ⟶ _)) =
      snd _ _ ≫ fst _ _ ≫ p := by
  have pointed {S : SSet.{u}} (z : S _⦋0⦌) :
      (const z : (Δ[0] : SSet.{u}) ⟶ S) = SSet.yonedaEquiv.symm z := by
    refine SSet.yonedaEquiv.injective ?_
    rw [SSet.yonedaEquiv_const, Equiv.apply_symm_apply]
  rw [← comp_const (stdSimplex.isTerminalObj₀.from W), pointed, diagramVertex,
    Equiv.symm_apply_apply, (expIhom K _).nat,
    (expSHom Δ[0] _).nat]
  change Δ[0] ◁ (K ◁ _) ≫ (expSHom _ _).Φ (uncurry (curry _)) = _
  rw [uncurry_curry, ← Category.assoc, (expSHom _ _).nat,
    expSHom_toEHom, whiskerLeft_snd, whiskerLeft_snd_assoc,
    whiskerLeft_fst_assoc]

/-- Restricted to the end `1` of the cone direction, the legs recover the diagram `p`. -/
theorem simplexLegs_face_one_eq
    {n : ℕ}
    (x : (coneSpace p) _⦋n⦌) :
    (const (stdSimplex.obj₀Equiv.symm 1 :
        (Δ[1] : SSet.{u}) _⦋0⦌) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ▷ (K ⊗ Δ[n]) ≫
          simplexLegs x =
      snd _ _ ≫ fst _ _ ≫ p := by
  have atDiagram := congrArg (· ≫ snd _ _) (simplexLegs_cond x)
  simp only [Category.assoc, lift_snd, comp_const] at atDiagram
  rw [simplexLegs_face, atDiagram]
  exact Φ_const_diagramVertex

end ConeSpace

section ConeLegs

variable {K : SSet.{u}}
  {p : K ⟶ nerve C}

/-- The initial vertex `0` of the interval `Δ¹`. -/
abbrev v₀ :
    (Δ[1] : SSet.{u}) _⦋0⦌ :=
  stdSimplex.obj₀Equiv.symm 0

/-- The final vertex `1` of the interval `Δ¹`. -/
abbrev v₁ :
    (Δ[1] : SSet.{u}) _⦋0⦌ :=
  stdSimplex.obj₀Equiv.symm 1

/-- The only `1`-simplex of the point `Δ⁰`. -/
abbrev t₁ :
    (Δ[0] : SSet.{u}) _⦋1⦌ :=
  stdSimplex.const 0 0 _

/-- The only `2`-simplex of the point `Δ⁰`. -/
abbrev t₂ :
    (Δ[0] : SSet.{u}) _⦋2⦌ :=
  stdSimplex.const 0 0 _

theorem pt_eq
    {n : ℕ} (x y : (Δ[0] : SSet.{u}) _⦋n⦌) :
    x = y := by
  refine SSet.stdSimplex.ext x y fun _ => ?_
  exact Subsingleton.elim (α := Fin 1) _ _

theorem δ_one_ι₁ :
    (Δ[1] : SSet.{u}).δ 1 ι₁ = v₀ := by
  refine SSet.stdSimplex.ext _ _ fun r => ?_
  fin_cases r; rfl

theorem δ_zero_ι₁ :
    (Δ[1] : SSet.{u}).δ 0 ι₁ = v₁ := by
  refine SSet.stdSimplex.ext _ _ fun r => ?_
  fin_cases r; rfl

theorem sδσ₂₀ :
    SimplexCategory.δ (2 : Fin 3) ≫ SimplexCategory.σ (0 : Fin 2) =
      SimplexCategory.σ (0 : Fin 1) ≫ SimplexCategory.δ (1 : Fin 2) := by
  ext r; fin_cases r <;> rfl

theorem sδσ₂₁ :
    SimplexCategory.δ (2 : Fin 3) ≫ SimplexCategory.σ (1 : Fin 2) = 𝟙 _ := by
  ext r; fin_cases r <;> rfl

theorem sδσ₀₀ :
    SimplexCategory.δ (0 : Fin 3) ≫ SimplexCategory.σ (0 : Fin 2) = 𝟙 _ := by
  ext r; fin_cases r <;> rfl

theorem sδσ₀₁ :
    SimplexCategory.δ (0 : Fin 3) ≫ SimplexCategory.σ (1 : Fin 2) =
      SimplexCategory.σ (0 : Fin 1) ≫ SimplexCategory.δ (0 : Fin 2) := by
  ext r; fin_cases r <;> rfl

theorem sδσ₁₀ :
    SimplexCategory.δ (1 : Fin 3) ≫ SimplexCategory.σ (0 : Fin 2) = 𝟙 _ := by
  ext r; fin_cases r <;> rfl

theorem sδσ₁₁ :
    SimplexCategory.δ (1 : Fin 3) ≫ SimplexCategory.σ (1 : Fin 2) = 𝟙 _ := by
  ext r; fin_cases r <;> rfl

theorem δδ_swap
    {X : SSet.{u}} (a : Fin 2) (b : Fin 3) (c : Fin 2) (d : Fin 3)
    (sq : SimplexCategory.δ a ≫ SimplexCategory.δ b =
      SimplexCategory.δ c ≫ SimplexCategory.δ d)
    (z : X _⦋2⦌) :
    X.δ a (X.δ b z) = X.δ c (X.δ d z) := by
  refine map_map_swap _ _ _ _ sq z

theorem δ_σ_zero
    {X : SSet.{u}} (j : Fin 2)
    (z : X _⦋0⦌) :
    X.δ j (X.σ 0 z) = z := by
  refine map_map_id _ _ ?_ z
  ext r
  fin_cases j <;> fin_cases r <;> rfl

/-- Over an edge `s`, the triangle `(0, s₀) → (0, s₁) → (1, s₁)`, which moves along `s` first and
along the cone direction second. -/
def triOne (s : K _⦋1⦌) :
    ((Δ[1] : SSet.{u}) ⊗ (K ⊗ Δ[0])) _⦋2⦌ :=
  ((Δ[1] : SSet.{u}).σ 0 ι₁, K.σ 1 s, t₂)

/-- Over an edge `s`, the triangle `(0, s₀) → (1, s₀) → (1, s₁)`, which moves along the cone
direction first and along `s` second. -/
def triTwo (s : K _⦋1⦌) :
    ((Δ[1] : SSet.{u}) ⊗ (K ⊗ Δ[0])) _⦋2⦌ :=
  ((Δ[1] : SSet.{u}).σ 1 ι₁, K.σ 0 s, t₂)

theorem triOne_δ₂ (s : K _⦋1⦌) :
    ((Δ[1] : SSet.{u}) ⊗ (K ⊗ Δ[0])).δ 2 (triOne s) =
      ((Δ[1] : SSet.{u}).σ 0 v₀, s, t₁) := by
  refine Prod.ext ?_ (Prod.ext ?_ (pt_eq _ _))
  exacts [(map_map_swap _ _ _ _ sδσ₂₀ _).trans (congrArg _ δ_one_ι₁),
    map_map_id _ _ sδσ₂₁ s]

theorem triOne_δ₀ (s : K _⦋1⦌) :
    ((Δ[1] : SSet.{u}) ⊗ (K ⊗ Δ[0])).δ 0 (triOne s) =
      (ι₁, K.σ 0 (K.δ 0 s), t₁) := by
  refine Prod.ext ?_ (Prod.ext ?_ (pt_eq _ _))
  exacts [map_map_id (S := (Δ[1] : SSet.{u})) _ _ sδσ₀₀ ι₁,
    map_map_swap _ _ _ _ sδσ₀₁ s]

theorem triOne_δ₁ (s : K _⦋1⦌) :
    ((Δ[1] : SSet.{u}) ⊗ (K ⊗ Δ[0])).δ 1 (triOne s) =
      (ι₁, s, t₁) := by
  refine Prod.ext ?_ (Prod.ext ?_ (pt_eq _ _))
  exacts [map_map_id (S := (Δ[1] : SSet.{u})) _ _ sδσ₁₀ ι₁,
    map_map_id _ _ sδσ₁₁ s]

theorem triTwo_δ₂ (s : K _⦋1⦌) :
    ((Δ[1] : SSet.{u}) ⊗ (K ⊗ Δ[0])).δ 2 (triTwo s) =
      (ι₁, K.σ 0 (K.δ 1 s), t₁) := by
  refine Prod.ext ?_ (Prod.ext ?_ (pt_eq _ _))
  exacts [map_map_id (S := (Δ[1] : SSet.{u})) _ _ sδσ₂₁ ι₁,
    map_map_swap _ _ _ _ sδσ₂₀ s]

theorem triTwo_δ₀ (s : K _⦋1⦌) :
    ((Δ[1] : SSet.{u}) ⊗ (K ⊗ Δ[0])).δ 0 (triTwo s) =
      ((Δ[1] : SSet.{u}).σ 0 v₁, s, t₁) := by
  refine Prod.ext ?_ (Prod.ext ?_ (pt_eq _ _))
  exacts [(map_map_swap _ _ _ _ sδσ₀₁ _).trans (congrArg _ δ_zero_ι₁),
    map_map_id _ _ sδσ₀₀ s]

theorem triTwo_δ₁ (s : K _⦋1⦌) :
    ((Δ[1] : SSet.{u}) ⊗ (K ⊗ Δ[0])).δ 1 (triTwo s) =
      (ι₁, s, t₁) := by
  refine Prod.ext ?_ (Prod.ext ?_ (pt_eq _ _))
  exacts [map_map_id (S := (Δ[1] : SSet.{u})) _ _ sδσ₁₁ ι₁,
    map_map_id _ _ sδσ₁₀ s]

/-- The only vertex of the point `Δ⁰`. -/
abbrev t₀ :
    (Δ[0] : SSet.{u}) _⦋0⦌ :=
  stdSimplex.const 0 0 _

theorem const_app_zero'
    {S T : SSet.{u}} (b : T _⦋0⦌)
    (a : S _⦋0⦌) :
    (const b : S ⟶ T).app _ a = b := by
  change T.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op b = b
  rw [SimplexCategory.const_eq_id, op_id]
  rw [Functor.map_id_apply]

theorem yonedaEquiv_symm_app_pt
    {S : SSet.{u}} (z : S _⦋0⦌)
    (o : (Δ[0] : SSet.{u}) _⦋0⦌) :
    (SSet.yonedaEquiv.symm z).app _ o = z := by
  have ho := pt_eq o (SSet.yonedaEquiv (𝟙 _))
  rw [ho, ← SSet.yonedaEquiv_comp, Category.id_comp,
    Equiv.apply_symm_apply]

theorem legs_vertex_zero
    {i j : ℕ}
    (x : (coneSpace p) _⦋i⦌) (s : K _⦋j⦌)
    (o : (Δ[0] : SSet.{u}) _⦋j⦌)
    (r : (Δ[i] : SSet.{u}) _⦋j⦌) :
    (simplexLegs x).app _
        (((const v₀ : (Δ[0] : SSet.{u}) ⟶ Δ[1]).app _ o, s, r) :
          ((Δ[1] : SSet.{u}) ⊗ (K ⊗ Δ[i])) _⦋j⦌) =
      (SSet.yonedaEquiv.symm
        ((pullback.snd _ _ : coneSpace p ⟶ _).app _ x)).app _ r := by
  have onFace := simplexLegs_face_zero_eq x
  exact congrArg
    (fun H => H.app _ ((o, (s, r)) : ((Δ[0] : SSet.{u}) ⊗ (K ⊗ Δ[i])) _⦋j⦌)) onFace

theorem legs_vertex_one
    {i j : ℕ}
    (x : (coneSpace p) _⦋i⦌) (s : K _⦋j⦌)
    (o : (Δ[0] : SSet.{u}) _⦋j⦌)
    (r : (Δ[i] : SSet.{u}) _⦋j⦌) :
    (simplexLegs x).app _
        (((const v₁ : (Δ[0] : SSet.{u}) ⟶ Δ[1]).app _ o, s, r) :
          ((Δ[1] : SSet.{u}) ⊗ (K ⊗ Δ[i])) _⦋j⦌) =
      p.app _ s := by
  have onFace := simplexLegs_face_one_eq x
  exact congrArg
    (fun H => H.app _ ((o, (s, r)) : ((Δ[0] : SSet.{u}) ⊗ (K ⊗ Δ[i])) _⦋j⦌)) onFace

theorem simplexLegs_app_zero
    (x : (coneSpace p) _⦋0⦌) (s : K _⦋1⦌) :
    (simplexLegs x).app _
        (((Δ[1] : SSet.{u}).σ 0 v₀, s, t₁) : ((Δ[1] : SSet.{u}) ⊗ (K ⊗ Δ[0])) _⦋1⦌) =
      (nerve C).σ 0 (coneApex x) := by
  have collapse : stdSimplex.objEquiv t₁.{u} = SimplexCategory.σ 0 := by
    ext r
    exact congrArg Fin.val (@Subsingleton.elim (Fin 1) _ _ _)
  rw [← const_app_one v₀ t₁]
  refine (legs_vertex_zero x s t₁ t₁).trans ?_
  change (nerve C).map (stdSimplex.objEquiv t₁.{u}).op _ = _
  rw [collapse]
  rfl

theorem simplexLegs_app_one
    (x : (coneSpace p) _⦋0⦌) (s : K _⦋1⦌) :
    (simplexLegs x).app _
        (((Δ[1] : SSet.{u}).σ 0 v₁, s, t₁) : ((Δ[1] : SSet.{u}) ⊗ (K ⊗ Δ[0])) _⦋1⦌) =
      p.app _ s := by
  rw [← const_app_one v₁ t₁]
  exact legs_vertex_one x s t₁ t₁

/-- For a vertex `s` of `K`, the component `apex ⟶ p s` of a cone. -/
def legEdgeAt
    (x : (coneSpace p) _⦋0⦌) (s : K _⦋0⦌) :
    (nerve C).Edge (coneApex x) (p.app _ s) :=
  Edge.mk
    ((simplexLegs x).app _
      ((ι₁, K.σ 0 s, t₁) : ((Δ[1] : SSet.{u}) ⊗ (K ⊗ Δ[0])) _⦋1⦌))
    (by
      have corner :
          ((Δ[1] : SSet.{u}) ⊗ (K ⊗ Δ[0])).δ 1
              ((ι₁, K.σ 0 s, t₁) : ((Δ[1] : SSet.{u}) ⊗ (K ⊗ Δ[0])) _⦋1⦌) =
            ((const v₀ : (Δ[0] : SSet.{u}) ⟶ Δ[1]).app _ t₀, s, t₀) := by
        refine Prod.ext ?_ (Prod.ext (δ_σ_zero 1 s) (pt_eq _ _))
        exact δ_one_ι₁.trans (const_app_zero' v₀ t₀).symm
      refine (δ_app (simplexLegs x) 1 _).trans ?_
      refine (congrArg ((simplexLegs x).app _) corner).trans ?_
      exact (legs_vertex_zero x s t₀ t₀).trans (yonedaEquiv_symm_app_pt _ _))
    (by
      have corner :
          ((Δ[1] : SSet.{u}) ⊗ (K ⊗ Δ[0])).δ 0
              ((ι₁, K.σ 0 s, t₁) : ((Δ[1] : SSet.{u}) ⊗ (K ⊗ Δ[0])) _⦋1⦌) =
            ((const v₁ : (Δ[0] : SSet.{u}) ⟶ Δ[1]).app _ t₀, s, t₀) := by
        refine Prod.ext ?_ (Prod.ext (δ_σ_zero 0 s) (pt_eq _ _))
        exact δ_zero_ι₁.trans (const_app_zero' v₁ t₀).symm
      refine (δ_app (simplexLegs x) 0 _).trans ?_
      refine (congrArg ((simplexLegs x).app _) corner).trans ?_
      exact legs_vertex_one x s t₀ t₀)

/-- The `2`-simplex of the nerve that the legs assign to `triOne s`. -/
abbrev legTriOne
    (x : (coneSpace p) _⦋0⦌) (s : K _⦋1⦌) :
    (nerve C) _⦋2⦌ :=
  (simplexLegs x).app _ (triOne s)

/-- The `2`-simplex of the nerve that the legs assign to `triTwo s`. -/
abbrev legTriTwo
    (x : (coneSpace p) _⦋0⦌) (s : K _⦋1⦌) :
    (nerve C) _⦋2⦌ :=
  (simplexLegs x).app _ (triTwo s)

/-- The edge `apex ⟶ p s₁` on the diagonal of the square that the legs span over an edge `s`. -/
def diagEdge
    (x : (coneSpace p) _⦋0⦌) (s : K _⦋1⦌) :
    (nerve C).Edge
      (coneApex x) (p.app _ (K.δ 0 s)) :=
  Edge.mk
    ((nerve C).δ 1 (legTriOne x s))
    (by
      have side : (nerve C).δ 2 (legTriOne x s) = (nerve C).σ 0 (coneApex x) :=
        (δ_app (simplexLegs x) 2 (triOne s)).trans
          ((congrArg ((simplexLegs x).app _) (triOne_δ₂ s)).trans (simplexLegs_app_zero x s))
      rw [δδ_swap 1 1 1 2 (by ext r; fin_cases r; rfl)]
      exact (congrArg ((nerve C).δ 1) side).trans (δ_σ_zero 1 _))
    (by
      have side : (nerve C).δ 0 (legTriOne x s) = (legEdgeAt x (K.δ 0 s)).edge :=
        (δ_app (simplexLegs x) 0 (triOne s)).trans
          (congrArg ((simplexLegs x).app _) (triOne_δ₀ s))
      rw [δδ_swap 0 1 0 0 (by ext r; fin_cases r; rfl)]
      exact (congrArg ((nerve C).δ 0) side).trans (legEdgeAt x (K.δ 0 s)).tgt_eq)

/-- The image `p s` of an edge `s`, as an edge from `p s₀` to `p s₁`. -/
def pEdge (s : K _⦋1⦌) :
    (nerve C).Edge
      (p.app _ (K.δ 1 s)) (p.app _ (K.δ 0 s)) :=
  Edge.mk
    (p.app _ s) (δ_app p 1 s) (δ_app p 0 s)

/-- Naturality of the legs of a cone over an edge `s` of `K`: following the leg at the source of `s`
by `p s` gives the leg at the target. -/
theorem legEdge_comm
    (x : (coneSpace p) _⦋0⦌) (s : K _⦋1⦌) :
    nerve.homEquiv (legEdgeAt x (K.δ 1 s)) ≫
        nerve.homEquiv (pEdge s) =
      nerve.homEquiv
        (legEdgeAt x (K.δ 0 s)) := by
  -- the legs carry faces of triangles to faces
  have face (j : Fin 3)
      {z : ((Δ[1] : SSet.{u}) ⊗ (K ⊗ Δ[0])) _⦋2⦌}
      {w : ((Δ[1] : SSet.{u}) ⊗ (K ⊗ Δ[0])) _⦋1⦌}
      (h : ((Δ[1] : SSet.{u}) ⊗ (K ⊗ Δ[0])).δ j z = w) :
      (nerve C).δ j ((simplexLegs x).app _ z) = (simplexLegs x).app _ w :=
    (δ_app (simplexLegs x) j z).trans (congrArg ((simplexLegs x).app _) h)
  -- the triangle whose first edge is degenerate at the apex
  have viaApex := nerve.homEquiv_comp (Edge.CompStruct.mk
    (e₀₁ := Edge.id (coneApex x))
    (e₁₂ := legEdgeAt x (K.δ 0 s))
    (e₀₂ := diagEdge x s)
    (legTriOne x s)
    ((face 2 (triOne_δ₂ s)).trans (simplexLegs_app_zero x s))
    (face 0 (triOne_δ₀ s))
    rfl)
  -- the triangle whose last edge is `p s`
  have viaLeg := nerve.homEquiv_comp (Edge.CompStruct.mk
    (e₀₁ := legEdgeAt x (K.δ 1 s))
    (e₁₂ := pEdge s)
    (e₀₂ := diagEdge x s)
    (legTriTwo x s)
    (face 2 (triTwo_δ₂ s))
    ((face 0 (triTwo_δ₀ s)).trans (simplexLegs_app_one x s))
    ((face 1 (triTwo_δ₁ s)).trans (face 1 (triOne_δ₁ s)).symm))
  refine viaLeg.trans (viaApex.symm.trans ?_)
  refine (congrArg (· ≫ nerve.homEquiv (legEdgeAt x (K.δ 0 s)))
    (nerve.homEquiv_id _)).trans ?_
  exact Category.id_comp _

end ConeLegs

section Mk

variable
  {K : SSet.{u}}
  {p : K ⟶ nerve C}

theorem mk_cond
    {m : ℕ}
    (H : (Δ[1] : SSet.{u}) ⊗ (K ⊗ Δ[m]) ⟶ nerve C)
    (a : (nerve C) _⦋m⦌)
    (hapex :
      ((const v₀ : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ▷ (K ⊗ Δ[m])) ≫ H =
        snd _ _ ≫ snd _ _ ≫
          SSet.yonedaEquiv.symm a)
    (hdiag :
      ((const v₁ : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ▷ (K ⊗ Δ[m])) ≫ H =
        snd _ _ ≫ fst _ _ ≫ p) :
    (expIhom K _).Φ.symm
          ((expSHom Δ[1] _).Φ.symm H) ≫
        lift
          ((ihom K).map ((nerve C).evVertex 0))
          ((ihom K).map ((nerve C).evVertex 1)) =
      SSet.yonedaEquiv.symm a ≫
        lift
          (curry
            (snd K (nerve C) ≫ (nerve C).toEHomStdSimplexZero))
          (const
            (diagramVertex
              (p ≫ (nerve C).toEHomStdSimplexZero))) := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  -- the end `0` carries the apex
  · rw [Category.assoc, Category.assoc, lift_fst, lift_fst]
    apply (expIhom K _).Φ.injective
    apply (expSHom Δ[0] _).Φ.injective
    rw [uncurry_comp_map, expSHom_evVertex]
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    rw [hapex, Φ_apex]
  -- the end `1` carries the diagram
  · rw [Category.assoc, Category.assoc, lift_snd, lift_snd, comp_const]
    apply (expIhom K _).Φ.injective
    apply (expSHom Δ[0] _).Φ.injective
    rw [uncurry_comp_map, expSHom_evVertex]
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    rw [hdiag, Φ_const_diagramVertex]

/-- Builds an `m`-simplex of the cone space out of its apex `a` and its legs `H`. -/
def mkSimplex
    {m : ℕ}
    (H : (Δ[1] : SSet.{u}) ⊗ (K ⊗ Δ[m]) ⟶ nerve C)
    (a : (nerve C) _⦋m⦌)
    (hapex :
      ((const v₀ : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ▷ (K ⊗ Δ[m])) ≫ H =
        snd _ _ ≫ snd _ _ ≫
          SSet.yonedaEquiv.symm a)
    (hdiag :
      ((const v₁ : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ▷ (K ⊗ Δ[m])) ≫ H =
        snd _ _ ≫ fst _ _ ≫ p) :
    (coneSpace p) _⦋m⦌ :=
  SSet.yonedaEquiv
    (pullback.lift
      ((expIhom K _).Φ.symm
        ((expSHom Δ[1] _).Φ.symm H))
      (SSet.yonedaEquiv.symm a)
      (mk_cond H a hapex hdiag))

theorem simplexLegs_mkSimplex
    {m : ℕ}
    (H : (Δ[1] : SSet.{u}) ⊗ (K ⊗ Δ[m]) ⟶ nerve C)
    (a : (nerve C) _⦋m⦌)
    (hapex) (hdiag) :
    simplexLegs
        (mkSimplex (p := p) H a hapex hdiag) =
      H := by
  rw [simplexLegs, mkSimplex]
  rw [← SSet.yonedaEquiv_comp, Equiv.symm_apply_apply]
  rw [pullback.lift_fst, Equiv.apply_symm_apply]
  exact Equiv.apply_symm_apply _ _

theorem apex_mkSimplex
    {m : ℕ}
    (H : (Δ[1] : SSet.{u}) ⊗ (K ⊗ Δ[m]) ⟶ nerve C)
    (a : (nerve C) _⦋m⦌)
    (hapex) (hdiag) :
    (pullback.snd _ _ : coneSpace p ⟶ _).app _
        (mkSimplex (p := p) H a hapex hdiag) =
      a := by
  rw [mkSimplex, ← SSet.yonedaEquiv_comp, pullback.lift_snd]
  exact Equiv.apply_symm_apply _ _

/-- A simplex of the cone space is determined by its legs together with its apex. -/
theorem simplex_ext
    {m : ℕ} {x y : (coneSpace p) _⦋m⦌}
    (hlegs :
      simplexLegs x = simplexLegs y)
    (hapex :
      (pullback.snd _ _ : coneSpace p ⟶ _).app _ x =
        (pullback.snd _ _ : coneSpace p ⟶ _).app _ y) :
    x = y := by
  refine SSet.yonedaEquiv.symm.injective ?_
  apply pullback.hom_ext
  · have hcurried := (expSHom Δ[1] _).Φ.injective hlegs
    rw [← yonedaEquiv_symm_app_eq, ← yonedaEquiv_symm_app_eq]
    exact (expIhom K _).Φ.injective hcurried
  · rw [← yonedaEquiv_symm_app_eq, ← yonedaEquiv_symm_app_eq]
    rw [hapex]

theorem edge_cases
    (s : (Δ[1] : SSet.{u}) _⦋1⦌) :
    s 0 = s 1 ∨ s 0 = 0 ∧ s 1 = 1 := by
  have table : ∀ i j : Fin 2, i ≤ j → i = j ∨ (i = 0 ∧ j = 1) := by decide
  have hmono := stdSimplex.monotone_apply s (show (0 : Fin 2) ≤ 1 from Fin.zero_le 1)
  exact table _ _ hmono

theorem edge_of_const
    {s : (Δ[1] : SSet.{u}) _⦋1⦌}
    (hs : s 0 = s 1) :
    s = (Δ[1] : SSet.{u}).σ 0 (stdSimplex.obj₀Equiv.symm (s 0)) :=
  SSet.stdSimplex.ext _ _ fun r => by
    fin_cases r
    exacts [rfl, hs.symm]

theorem edge_of_ι
    {s : (Δ[1] : SSet.{u}) _⦋1⦌}
    (hs₀ : s 0 = 0) (hs₁ : s 1 = 1) :
    s = ι₁ :=
  SSet.stdSimplex.ext _ _ fun r => by
    fin_cases r
    exacts [hs₀, hs₁]

/-- For a diagram in a nerve, two vertices of the cone space coincide as soon as they have the same
apex and the same leg at every vertex of `K`. -/
theorem vertex_ext
    {x y : (coneSpace p) _⦋0⦌}
    (hapex : coneApex x = coneApex y)
    (hleg : ∀ r : K _⦋0⦌,
      (legEdgeAt x r).edge = (legEdgeAt y r).edge) :
    x = y := by
  refine simplex_ext ?_ hapex
  apply esep_nerve C
  rintro ⟨a, s, o⟩
  obtain rfl : o = t₁ := pt_eq _ _
  rcases edge_cases a with hflat | ⟨ha₀, ha₁⟩
  · -- a degenerate edge of `Δ¹` only sees the apex or the diagram
    rw [edge_of_const hflat]
    obtain ⟨r, hr⟩ : ∃ r : Fin 2, stdSimplex.obj₀Equiv.symm (a 0) =
        (stdSimplex.obj₀Equiv.symm r : (Δ[1] : SSet.{u}) _⦋0⦌) := ⟨_, rfl⟩
    rw [hr]
    fin_cases r
    · refine (simplexLegs_app_zero x s).trans ?_
      refine Eq.trans ?_ (simplexLegs_app_zero y s).symm
      exact congrArg ((nerve C).σ 0) hapex
    · refine (simplexLegs_app_one x s).trans ?_
      exact (simplexLegs_app_one y s).symm
  · -- the other edge is the diagonal of a triangle with known outer edges
    rw [edge_of_ι ha₀ ha₁]
    have start (z : (coneSpace p) _⦋0⦌) :
        (nerve C).δ 2 (legTriTwo z s) = (legEdgeAt z (K.δ 1 s)).edge :=
      (δ_app _ 2 _).trans (congrArg _ (triTwo_δ₂ s))
    have finish (z : (coneSpace p) _⦋0⦌) :
        (nerve C).δ 0 (legTriTwo z s) = p.app (op ⦋1⦌) s :=
      ((δ_app _ 0 _).trans (congrArg _ (triTwo_δ₀ s))).trans (simplexLegs_app_one z s)
    have same : legTriTwo x s = legTriTwo y s := nerve_eq_of_δ
      ((start x).trans ((hleg (K.δ 1 s)).trans (start y).symm))
      ((finish x).trans (finish y).symm)
    have diag := congrArg ((nerve C).δ 1) same
    rwa [δ_app, δ_app, triTwo_δ₁] at diag

end Mk

/-- `T` is *subterminal*: every `W` has at most one map to `T`. -/
def Subterminal (T : SSet.{u}) : Prop :=
  ∀ ⦃W : SSet.{u}⦄ (f g : W ⟶ T), f = g

theorem sub_point :
    Subterminal (Δ[0] : SSet.{u}) := by
  intro _ f g
  exact stdSimplex.isTerminalObj₀.hom_ext f g

theorem triv
    {T : SSet.{u}} (hT : Subterminal T)
    (pt : Δ[0] ⟶ T) :
    trivialFibrations (toUnit T) := by
  intro _ B _ _
  refine ⟨fun {_ _} _ => ⟨⟨?_⟩⟩⟩
  exact ⟨stdSimplex.isTerminalObj₀.from B ≫ pt, hT _ _, toUnit_unique _ _⟩

/-- The map `S^{Δ¹} ⟶ S` that evaluates at the vertex `r` of `Δ¹`. -/
abbrev evv
    (S : SSet.{u}) (r : Fin 2) :
    (ihom Δ[1]).obj S ⟶ S :=
  lift
      (const (stdSimplex.obj₀Equiv.symm r))
      (𝟙 _) ≫
    (ihom.ev Δ[1]).app S

theorem uncurry_app_const
    {W S : SSet.{u}}
    (H : W ⟶ (ihom Δ[1]).obj S)
    (r : Fin 2) {i : SimplexCategoryᵒᵖ}
    (w : W.obj i) :
    (uncurry H).app _
        (((const (stdSimplex.obj₀Equiv.symm r) : W ⟶ Δ[1]).app _ w, w) :
          (Δ[1] ⊗ W).obj i) =
      (H ≫ evv S r).app _ w := by
  rw [uncurry_eq]
  rfl

/-- The pullback that defines `homSpace S x y`, written out. -/
abbrev HS
    (S : SSet.{u}) (x y : S _⦋0⦌) :
    SSet.{u} :=
  pullback
    (lift (evv S 0) (evv S 1))
    (lift (const (X := Δ[0]) x) (const y))

/-- If `S` is edge-separated and has at most one edge from `x` to `y`, then the mapping space from
`x` to `y` is subterminal. -/
theorem sub_homSpace
    {S : SSet.{u}} (hS : ESep S)
    (x y : S _⦋0⦌)
    (huniq : ∀ a b : S.Edge x y, a = b) :
    Subterminal (homSpace S x y) := by
  change Subterminal (HS S x y)
  intro W f g
  -- the two ends of a family of paths are constant
  have ends (h : W ⟶ HS S x y) :
      (h ≫ pullback.fst _ _) ≫ evv S 0 = const x ∧ (h ≫ pullback.fst _ _) ≫ evv S 1 = const y := by
    have sq := pullback.condition
      (f := lift (evv S 0) (evv S 1))
      (g := lift (const (X := Δ[0]) x) (const y))
    have sq₀ := congrArg (fun q => h ≫ q ≫ CartesianMonoidalCategory.fst S S) sq
    have sq₁ := congrArg (fun q => h ≫ q ≫ CartesianMonoidalCategory.snd S S) sq
    simp only [Category.assoc, lift_fst, lift_snd, comp_const] at sq₀ sq₁
    exact ⟨sq₀, sq₁⟩
  apply pullback.hom_ext
  swap
  · exact sub_point _ _
  apply uncurry_injective
  apply hS
  rintro ⟨s, w⟩
  obtain hs | ⟨hs₀, hs₁⟩ := edge_cases s
  · have hconst : s = (const (stdSimplex.obj₀Equiv.symm (s 0)) : W ⟶ Δ[1]).app _ w := by
      apply SSet.stdSimplex.ext
      intro r
      fin_cases r
      · rfl
      · exact hs.symm
    rw [hconst, uncurry_app_const, uncurry_app_const]
    generalize s 0 = r
    fin_cases r
    · exact congrArg (fun q => q.app _ w) ((ends f).1.trans (ends g).1.symm)
    · exact congrArg (fun q => q.app _ w) ((ends f).2.trans (ends g).2.symm)
  · -- a face of the edge over `(s, w)` is an evaluation at a vertex of `Δ¹`
    have face (i j : Fin 2) (hi : s i = i)
        (hj : (SimplexCategory.δ j : ⦋0⦌ ⟶ ⦋1⦌) = SimplexCategory.const ⦋0⦌ ⦋1⦌ i)
        (H : W ⟶ (ihom Δ[1]).obj S) :
        S.δ j ((uncurry H).app _ ((s, w) : (Δ[1] ⊗ W) _⦋1⦌)) =
          (H ≫ evv S i).app _ (W.δ j w) := by
      have hv : (Δ[1] : SSet.{u}).map (SimplexCategory.δ j).op s =
          (const (stdSimplex.obj₀Equiv.symm i) : W ⟶ Δ[1]).app _ (W.δ j w) := by
        apply SSet.stdSimplex.ext
        intro r
        fin_cases r
        show s ((SimplexCategory.δ j).toOrderHom 0) = i
        rw [hj]
        exact hi
      refine (NatTrans.naturality_apply (uncurry H)
        (SimplexCategory.δ j : ⦋0⦌ ⟶ ⦋1⦌).op ((s, w) : (Δ[1] ⊗ W) _⦋1⦌)).symm.trans ?_
      change (uncurry H).app _
        ((Δ[1] : SSet.{u}).map (SimplexCategory.δ j).op s, W.δ j w) =
          (H ≫ evv S i).app _ (W.δ j w)
      rw [hv]
      exact uncurry_app_const H i _
    have src (h : W ⟶ HS S x y) :
        S.δ 1 ((uncurry (h ≫ pullback.fst _ _)).app _ ((s, w) : (Δ[1] ⊗ W) _⦋1⦌)) = x := by
      refine (face 0 1 hs₀ (by ext r; fin_cases r; rfl) _).trans ?_
      rw [(ends h).1, const_app_zero']
    have tgt (h : W ⟶ HS S x y) :
        S.δ 0 ((uncurry (h ≫ pullback.fst _ _)).app _ ((s, w) : (Δ[1] ⊗ W) _⦋1⦌)) = y := by
      refine (face 1 0 hs₁ (by ext r; fin_cases r; rfl) _).trans ?_
      rw [(ends h).2, const_app_zero']
    have coincide := huniq
      (Edge.mk _ (src f) (tgt f))
      (Edge.mk _ (src g) (tgt g))
    exact congrArg Edge.edge coincide

/-- An edge `x ⟶ y` of `S`, seen as a point of the mapping space `homSpace S x y`. -/
def homSpacePoint
    {S : SSet.{u}} {x y : S _⦋0⦌}
    (a : S.Edge x y) :
    Δ[0] ⟶ homSpace S x y := by
  change Δ[0] ⟶ HS S x y
  refine pullback.lift
    (curry
      (CartesianMonoidalCategory.fst Δ[1] Δ[0] ≫
        yonedaEquiv.symm a.edge))
    (𝟙 _) ?_
  have value (r : Fin 2) (z : S _⦋0⦌) (hz : S.δ (1 - r) a.edge = z) :
      curry
          (CartesianMonoidalCategory.fst Δ[1] Δ[0] ≫
            yonedaEquiv.symm a.edge) ≫
          evv S r =
        const z := by
    apply yonedaEquiv.injective
    conv_rhs =>
      rw [← Category.id_comp (const z)]
      rw [yonedaEquiv_comp, const_app_zero']
    rw [← Category.id_comp (curry _ ≫ evv S r)]
    rw [yonedaEquiv_comp, ← uncurry_app_const, uncurry_curry]
    change (yonedaEquiv.symm a.edge).app _
        ((const (stdSimplex.obj₀Equiv.symm r) :
          Δ[0] ⟶ Δ[1]).app _ (yonedaEquiv (𝟙 Δ[0]))) =
      z
    rw [const_app_zero', ← hz]
    fin_cases r <;>
      exact congrArg (fun φ : ⦋0⦌ ⟶ ⦋1⦌ => S.map φ.op a.edge) (by ext j; fin_cases j; rfl)
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · simp only [Category.id_comp, Category.assoc, lift_fst]
    exact value 0 x a.src_eq
  · simp only [Category.id_comp, Category.assoc, lift_snd]
    exact value 1 y a.tgt_eq

/-- In an edge-separated simplicial set, a vertex that receives exactly one edge from each vertex is
terminal. -/
theorem isHomTerminal_of_esep
    {S : SSet.{u}} (hS : ESep S)
    (x : S _⦋0⦌)
    (huniq : ∀ y, ∀ a b : S.Edge y x, a = b)
    (hex : ∀ y, Nonempty (S.Edge y x)) :
    IsHomTerminal S x := by
  intro y
  obtain ⟨a⟩ := hex y
  exact triv (sub_homSpace hS y x (huniq y)) (homSpacePoint a)

section ConeEdge

variable
  {K : SSet.{u}}
  {p : K ⟶ nerve C}

/-- Over a vertex `s` of `K`, the half `(0, 0) → (0, 1) → (1, 1)` of the square in
`Δ¹ × (K × Δ¹)`. -/
def sqA (s : K _⦋0⦌) :
    ((Δ[1] : SSet.{u}) ⊗ (K ⊗ Δ[1])) _⦋2⦌ :=
  ((Δ[1] : SSet.{u}).σ 0 ι₁,
    K.σ 0 (K.σ 0 s),
    (Δ[1] : SSet.{u}).σ 1 ι₁)

/-- Over a vertex `s` of `K`, the half `(0, 0) → (1, 0) → (1, 1)` of the square in
`Δ¹ × (K × Δ¹)`. -/
def sqB (s : K _⦋0⦌) :
    ((Δ[1] : SSet.{u}) ⊗ (K ⊗ Δ[1])) _⦋2⦌ :=
  ((Δ[1] : SSet.{u}).σ 1 ι₁,
    K.σ 0 (K.σ 0 s),
    (Δ[1] : SSet.{u}).σ 0 ι₁)

theorem σσ_δ₂ (s : K _⦋0⦌) :
    K.δ 2 (K.σ 0 (K.σ 0 s)) = K.σ 0 s := by
  refine (map_map_swap _ _ _ _ sδσ₂₀ (K.σ 0 s)).trans ?_
  exact congrArg (K.σ 0) (δ_σ_zero 1 s)

theorem sqA_δ₂ (s : K _⦋0⦌) :
    ((Δ[1] : SSet.{u}) ⊗ (K ⊗ Δ[1])).δ 2 (sqA s) =
      ((Δ[1] : SSet.{u}).σ 0 v₀, K.σ 0 s, ι₁) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · exact (map_map_swap _ _ _ _ sδσ₂₀ _).trans (congrArg _ δ_one_ι₁)
  · exact σσ_δ₂ s
  · exact map_map_id (S := (Δ[1] : SSet.{u})) _ _ sδσ₂₁ ι₁

theorem sqA_δ₀ (s : K _⦋0⦌) :
    ((Δ[1] : SSet.{u}) ⊗ (K ⊗ Δ[1])).δ 0 (sqA s) =
      (ι₁, K.σ 0 s, (Δ[1] : SSet.{u}).σ 0 v₁) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · exact map_map_id (S := (Δ[1] : SSet.{u})) _ _ sδσ₀₀ ι₁
  · exact map_map_id _ _ sδσ₀₀ _
  · exact (map_map_swap _ _ _ _ sδσ₀₁ _).trans (congrArg _ δ_zero_ι₁)

theorem sqA_δ₁ (s : K _⦋0⦌) :
    ((Δ[1] : SSet.{u}) ⊗ (K ⊗ Δ[1])).δ 1 (sqA s) =
      (ι₁, K.σ 0 s, ι₁) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · exact map_map_id (S := (Δ[1] : SSet.{u})) _ _ sδσ₁₀ ι₁
  · exact map_map_id _ _ sδσ₁₀ _
  · exact map_map_id (S := (Δ[1] : SSet.{u})) _ _ sδσ₁₁ ι₁

theorem sqB_δ₂ (s : K _⦋0⦌) :
    ((Δ[1] : SSet.{u}) ⊗ (K ⊗ Δ[1])).δ 2 (sqB s) =
      (ι₁, K.σ 0 s, (Δ[1] : SSet.{u}).σ 0 v₀) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · exact map_map_id (S := (Δ[1] : SSet.{u})) _ _ sδσ₂₁ ι₁
  · exact σσ_δ₂ s
  · exact (map_map_swap _ _ _ _ sδσ₂₀ _).trans (congrArg _ δ_one_ι₁)

theorem sqB_δ₀ (s : K _⦋0⦌) :
    ((Δ[1] : SSet.{u}) ⊗ (K ⊗ Δ[1])).δ 0 (sqB s) =
      ((Δ[1] : SSet.{u}).σ 0 v₁, K.σ 0 s, ι₁) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · exact (map_map_swap _ _ _ _ sδσ₀₁ _).trans (congrArg _ δ_zero_ι₁)
  · exact map_map_id _ _ sδσ₀₀ _
  · exact map_map_id (S := (Δ[1] : SSet.{u})) _ _ sδσ₀₀ ι₁

theorem sqB_δ₁ (s : K _⦋0⦌) :
    ((Δ[1] : SSet.{u}) ⊗ (K ⊗ Δ[1])).δ 1 (sqB s) =
      (ι₁, K.σ 0 s, ι₁) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · exact map_map_id (S := (Δ[1] : SSet.{u})) _ _ sδσ₁₁ ι₁
  · exact map_map_id _ _ sδσ₁₀ _
  · exact map_map_id (S := (Δ[1] : SSet.{u})) _ _ sδσ₁₀ ι₁

theorem map_δ₁_t₁ :
    (SSet.stdSimplex.map (SimplexCategory.δ 1)).app _
        t₁.{u} =
      (Δ[1] : SSet.{u}).σ 0 v₀ := by
  apply SSet.stdSimplex.ext
  intro r
  fin_cases r <;> rfl

theorem map_δ₀_t₁ :
    (SSet.stdSimplex.map (SimplexCategory.δ 0)).app _
        t₁.{u} =
      (Δ[1] : SSet.{u}).σ 0 v₁ := by
  apply SSet.stdSimplex.ext
  intro r
  fin_cases r <;> rfl

/-- An edge of the cone space projects to an edge of `N C` between the apexes. -/
def apexEdge
    {x y : (coneSpace p) _⦋0⦌}
    (a : (coneSpace p).Edge x y) :
    (nerve C).Edge (coneApex x) (coneApex y) :=
  Edge.mk
    ((pullback.snd _ _ : coneSpace p ⟶ _).app _ a.edge)
    ((δ_app _ 1 _).trans (congrArg _ a.src_eq))
    ((δ_app _ 0 _).trans (congrArg _ a.tgt_eq))

theorem legs_edge_src
    {x y : (coneSpace p) _⦋0⦌}
    (a : (coneSpace p).Edge x y) (s : K _⦋0⦌) :
    (simplexLegs a.edge).app _
        ((ι₁, K.σ 0 s, (Δ[1] : SSet.{u}).σ 0 v₀) :
          ((Δ[1] : SSet.{u}) ⊗ (K ⊗ Δ[1])) _⦋1⦌) =
      (legEdgeAt x s).edge := by
  have face := congrArg
    (fun F => F.app _
      ((ι₁, K.σ 0 s, t₁) : ((Δ[1] : SSet.{u}) ⊗ (K ⊗ Δ[0])) _⦋1⦌))
    (simplexLegs_map (SimplexCategory.δ 1) a.edge)
  have vert := congrArg
    (fun z : (coneSpace p) _⦋0⦌ => (simplexLegs z).app _
      ((ι₁, K.σ 0 s, t₁) : ((Δ[1] : SSet.{u}) ⊗ (K ⊗ Δ[0])) _⦋1⦌))
    a.src_eq
  beta_reduce at face vert
  rw [← map_δ₁_t₁]
  exact face.symm.trans vert

theorem legs_edge_tgt
    {x y : (coneSpace p) _⦋0⦌}
    (a : (coneSpace p).Edge x y) (s : K _⦋0⦌) :
    (simplexLegs a.edge).app _
        ((ι₁, K.σ 0 s, (Δ[1] : SSet.{u}).σ 0 v₁) :
          ((Δ[1] : SSet.{u}) ⊗ (K ⊗ Δ[1])) _⦋1⦌) =
      (legEdgeAt y s).edge := by
  have face := congrArg
    (fun F => F.app _
      ((ι₁, K.σ 0 s, t₁) : ((Δ[1] : SSet.{u}) ⊗ (K ⊗ Δ[0])) _⦋1⦌))
    (simplexLegs_map (SimplexCategory.δ 0) a.edge)
  have vert := congrArg
    (fun z : (coneSpace p) _⦋0⦌ => (simplexLegs z).app _
      ((ι₁, K.σ 0 s, t₁) : ((Δ[1] : SSet.{u}) ⊗ (K ⊗ Δ[0])) _⦋1⦌))
    a.tgt_eq
  beta_reduce at face vert
  rw [← map_δ₀_t₁]
  exact face.symm.trans vert

/-- For an edge `x ⟶ y` of the cone space, each leg of `x` factors as the apex edge followed by
the corresponding leg of `y`. -/
theorem apex_comm
    {x y : (coneSpace p) _⦋0⦌}
    (a : (coneSpace p).Edge x y) (s : K _⦋0⦌) :
    nerve.homEquiv (apexEdge a) ≫
        nerve.homEquiv (legEdgeAt y s) =
      nerve.homEquiv (legEdgeAt x s) := by
  -- the sides of the square over the two ends of the first factor
  have bottom :
      (simplexLegs a.edge).app _
          (((Δ[1] : SSet.{u}).σ 0 v₀, K.σ 0 s, ι₁) :
            ((Δ[1] : SSet.{u}) ⊗ (K ⊗ Δ[1])) _⦋1⦌) =
        (apexEdge a).edge := by
    rw [← const_app_one v₀ t₁,
      legs_vertex_zero,
      yonedaEquiv_symm_app_ι₁]
    rfl
  have top :
      (simplexLegs a.edge).app _
          (((Δ[1] : SSet.{u}).σ 0 v₁, K.σ 0 s, ι₁) :
            ((Δ[1] : SSet.{u}) ⊗ (K ⊗ Δ[1])) _⦋1⦌) =
        (nerve C).σ 0 (p.app _ s) := by
    rw [← const_app_one v₁ t₁,
      legs_vertex_one]
    exact NatTrans.naturality_apply p _ s
  -- the faces of the two triangles
  have lower₂ :
      (nerve C).δ 2 ((simplexLegs a.edge).app _ (sqA s)) = (apexEdge a).edge :=
    (δ_app _ 2 _).trans ((congrArg _ (sqA_δ₂ s)).trans bottom)
  have lower₀ :
      (nerve C).δ 0 ((simplexLegs a.edge).app _ (sqA s)) = (legEdgeAt y s).edge :=
    (δ_app _ 0 _).trans ((congrArg _ (sqA_δ₀ s)).trans (legs_edge_tgt a s))
  have upper₂ :
      (nerve C).δ 2 ((simplexLegs a.edge).app _ (sqB s)) = (legEdgeAt x s).edge :=
    (δ_app _ 2 _).trans ((congrArg _ (sqB_δ₂ s)).trans (legs_edge_src a s))
  have upper₀ :
      (nerve C).δ 0 ((simplexLegs a.edge).app _ (sqB s)) = (nerve C).σ 0 (p.app _ s) :=
    (δ_app _ 0 _).trans ((congrArg _ (sqB_δ₀ s)).trans top)
  have shared :
      (nerve C).δ 1 ((simplexLegs a.edge).app _ (sqB s)) =
        (nerve C).δ 1 ((simplexLegs a.edge).app _ (sqA s)) :=
    ((δ_app _ 1 _).trans (congrArg _ (sqB_δ₁ s))).trans
      ((δ_app _ 1 _).trans (congrArg _ (sqA_δ₁ s))).symm
  -- the diagonal along which the triangles meet
  let diag : (nerve C).Edge (coneApex x) (p.app _ s) :=
    Edge.mk ((nerve C).δ 1 ((simplexLegs a.edge).app _ (sqA s)))
      (by
        rw [δδ_swap 1 1 1 2 (by ext r; fin_cases r; rfl)]
        exact (congrArg ((nerve C).δ 1) lower₂).trans (apexEdge a).src_eq)
      (by
        rw [δδ_swap 0 1 0 0 (by ext r; fin_cases r; rfl)]
        exact (congrArg ((nerve C).δ 0) lower₀).trans (legEdgeAt y s).tgt_eq)
  have lower := nerve.homEquiv_comp
    (Edge.CompStruct.mk ((simplexLegs a.edge).app _ (sqA s))
      (e₀₁ := apexEdge a) (e₁₂ := legEdgeAt y s) (e₀₂ := diag)
      lower₂ lower₀ rfl)
  have upper := nerve.homEquiv_comp
    (Edge.CompStruct.mk ((simplexLegs a.edge).app _ (sqB s))
      (e₀₁ := legEdgeAt x s) (e₁₂ := Edge.id (p.app _ s)) (e₀₂ := diag)
      upper₂ upper₀ shared)
  refine (lower.trans upper.symm).trans ?_
  exact (congrArg (nerve.homEquiv (legEdgeAt x s) ≫ ·)
    (nerve.homEquiv_id _)).trans (Category.comp_id _)

/-- Legs are compatible with the diagram: following the leg at `s` by the image of an edge from
`s` to `t` gives the leg at `t`. -/
theorem legEdge_comm'
    (z : (coneSpace p) _⦋0⦌) (q : K _⦋1⦌)
    {s t : K _⦋0⦌}
    (hs : K.δ 1 q = s) (ht : K.δ 0 q = t)
    (a : (nerve C).Edge (p.app _ s) (p.app _ t))
    (ha : a.edge = p.app _ q) :
    nerve.homEquiv (legEdgeAt z s) ≫
        nerve.homEquiv a =
      nerve.homEquiv (legEdgeAt z t) := by
  subst hs
  subst ht
  have image : a = pEdge q := Edge.ext ha
  subst image
  exact legEdge_comm z q

theorem edge_eq_mk₁
    {b c : ComposableArrows C 0}
    (a : (nerve C).Edge b c) :
    a.edge =
      ComposableArrows.mk₁ (nerve.homEquiv a) :=
  (congrArg Edge.edge (nerve.homEquiv.symm_apply_apply a)).symm

end ConeEdge

section Cyl

variable {J : Type u}
  [SmallCategory J]

/-- The comparison map from `Δ¹ × (N J × Δ¹)` to the nerve of `[1] × (J × [1])`. -/
def tripleNerve :
    (Δ[1] : SSet.{u}) ⊗
        (nerve J ⊗ Δ[1]) ⟶
      nerve
        (ULift.{u} (Fin 2) × J × ULift.{u} (Fin 2)) where
  app k := ↾fun q =>
    ((stdSimplex.isoNerve 1).hom.app k q.1).prod'
      (q.2.1.prod' ((stdSimplex.isoNerve 1).hom.app k q.2.2))
  naturality k k' θ := ConcreteCategory.hom_ext _ _ fun q => by
    change
      ((stdSimplex.isoNerve 1).hom.app k' ((Δ[1] : SSet.{u}).map θ q.1)).prod'
        (((nerve J).map θ q.2.1).prod'
          ((stdSimplex.isoNerve 1).hom.app k' ((Δ[1] : SSet.{u}).map θ q.2.2))) = _
    rw [NatTrans.naturality_apply,
      NatTrans.naturality_apply]
    rfl

variable {P : J ⥤ C}

/-- The functor `[1] ⥤ [1]` that forgets the universe lift. -/
abbrev downF :
    ULift.{u} (Fin 2) ⥤ Fin 2 :=
  Monotone.functor (f := fun r : ULift.{u} (Fin 2) => r.down) (fun _ _ hr => hr)

variable (c : Cone P) {x : C} (h : x ⟶ c.pt)

/-- The natural transposition of the arrow `h` into `P`: its component at `(j, t)` is the part
of `h` from `t` to `1`, followed by the projection `π_j`. -/
def cylTrans :
    (CategoryTheory.Prod.snd J (ULift.{u} (Fin 2)) ⋙
        downF ⋙ ComposableArrows.mk₁ h) ⟶
      (CategoryTheory.Prod.fst J
        (ULift.{u} (Fin 2)) ⋙ P) where
  app z := (ComposableArrows.mk₁ h).map (homOfLE (Fin.le_last z.2.down)) ≫ c.π.app z.1
  naturality z z' g := by
    have legs : c.π.app z.1 ≫ P.map g.1 = c.π.app z'.1 := c.w g.1
    have compose (α : z.2.down ⟶ z'.2.down) (β : z'.2.down ⟶ (1 : Fin 2))
        (γ : z.2.down ⟶ (1 : Fin 2)) :
        (ComposableArrows.mk₁ h).map α ≫ (ComposableArrows.mk₁ h).map β =
          (ComposableArrows.mk₁ h).map γ := by
      rw [← Functor.map_comp]
      exact congrArg _ (Subsingleton.elim (α ≫ β) γ)
    exact (Category.assoc _ _ _).symm
      |>.trans (congrArg (· ≫ c.π.app z'.1) (compose (downF.map g.2) _ _))
      |>.trans (congrArg (_ ≫ ·) legs.symm)
      |>.trans (Category.assoc _ _ _).symm

/-- The functor `[1] × (J × [1]) ⥤ C` encoding the homotopy of cones from `h^* c` to `c`. -/
def cylFunctor :
    ULift.{u} (Fin 2) × J × ULift.{u} (Fin 2) ⥤ C :=
  Functor.uncurry.obj
    (downF ⋙ ComposableArrows.mk₁ (cylTrans c h))

/-- The simplicial map `Δ¹ × (N J × Δ¹) ⟶ N C` induced by `cylFunctor`. -/
def cylMap :
    (Δ[1] : SSet.{u}) ⊗
        (nerve J ⊗ Δ[1]) ⟶
      nerve C :=
  tripleNerve ≫
    nerveMap (cylFunctor c h)

theorem cyl_map_t0
    {q q' : J × ULift.{u} (Fin 2)}
    (g : ((⟨0⟩ : ULift.{u} (Fin 2)), q) ⟶
      ((⟨0⟩ : ULift.{u} (Fin 2)), q')) :
    (cylFunctor c h).map g =
      (ComposableArrows.mk₁ h).map (downF.map g.2.2) := by
  have still := Subsingleton.elim g.1 (𝟙 _)
  change
    ((downF ⋙ ComposableArrows.mk₁ (cylTrans c h)).map g.1).app q ≫ _ = _
  rw [still]
  simp only [NatTrans.id_app, CategoryTheory.Functor.map_id]
  exact Category.id_comp _

theorem cyl_map_t1
    {q q' : J × ULift.{u} (Fin 2)}
    (g : ((⟨1⟩ : ULift.{u} (Fin 2)), q) ⟶
      ((⟨1⟩ : ULift.{u} (Fin 2)), q')) :
    (cylFunctor c h).map g =
      P.map g.2.1 := by
  have still := Subsingleton.elim g.1 (𝟙 _)
  change
    ((downF ⋙ ComposableArrows.mk₁ (cylTrans c h)).map g.1).app q ≫
      P.map g.2.1 = _
  rw [still]
  simp only [NatTrans.id_app, CategoryTheory.Functor.map_id]
  exact Category.id_comp _

theorem cylMap_zero :
    ((const v₀ : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ▷
          (nerve J ⊗ Δ[1])) ≫
        cylMap c h =
      snd _ _ ≫ snd _ _ ≫
        SSet.yonedaEquiv.symm (ComposableArrows.mk₁ h) := by
  apply esep_nerve C
  rintro ⟨o, b, r⟩
  exact ComposableArrows.ext₁ rfl rfl <| by
    exact (cyl_map_t0 c h _).trans
      ((Category.id_comp _).trans (Category.comp_id _)).symm

theorem cylMap_one :
    ((const v₁ : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ▷
          (nerve J ⊗ Δ[1])) ≫
        cylMap c h =
      snd _ _ ≫
        fst _ _ ≫ nerveMap P := by
  apply esep_nerve C
  rintro ⟨o, b, r⟩
  exact ComposableArrows.ext₁ rfl rfl <| by
    exact (cyl_map_t1 c h _).trans
      ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- The homotopy `cylMap`, regarded as an edge `h^* c ⟶ c` of the cone space. -/
noncomputable def cylEdge :
    (coneSpace (nerveMap P)) _⦋1⦌ :=
  mkSimplex (cylMap c h) (ComposableArrows.mk₁ h)
    (cylMap_zero c h) (cylMap_one c h)

theorem apex_δ_cylEdge (r : Fin 2) :
    coneApex
        ((coneSpace (nerveMap P)).δ r (cylEdge c h)) =
      (nerve C).δ r (ComposableArrows.mk₁ h) := by
  have whole := apex_mkSimplex (cylMap c h) (ComposableArrows.mk₁ h)
    (cylMap_zero c h) (cylMap_one c h)
  rw [coneApex, ← δ_app]
  exact congrArg ((nerve C).δ r) whole

theorem legs_δ_cylEdge (r : Fin 2) :
    simplexLegs
        ((coneSpace (nerveMap P)).δ r (cylEdge c h)) =
      (Δ[1] : SSet.{u}) ◁
          (nerve J ◁ SSet.stdSimplex.map (SimplexCategory.δ r)) ≫
        cylMap c h := by
  refine (simplexLegs_map (SimplexCategory.δ r) (cylEdge c h)).trans ?_
  exact congrArg
    (fun F =>
      (Δ[1] : SSet.{u}) ◁
          (nerve J ◁ SSet.stdSimplex.map (SimplexCategory.δ r)) ≫ F)
    (simplexLegs_mkSimplex (cylMap c h) (ComposableArrows.mk₁ h) _ _)

theorem cylMap_leg₀ (j : J) :
    (cylMap c h).app _
        ((ι₁, (nerve J).σ 0 (nerveEquiv.symm j), (Δ[1] : SSet.{u}).σ 0 v₀) :
          ((Δ[1] : SSet.{u}) ⊗ (nerve J ⊗ Δ[1])) _⦋1⦌) =
      ComposableArrows.mk₁ (h ≫ c.π.app j) := by
  exact ComposableArrows.ext₁ rfl rfl <| by
    change (h ≫ c.π.app j) ≫ P.map (𝟙 j) = 𝟙 _ ≫ (h ≫ c.π.app j) ≫ 𝟙 _
    simp only [P.map_id, Category.comp_id, Category.id_comp]

theorem cylMap_leg₁ (j : J) :
    (cylMap c h).app _
        ((ι₁, (nerve J).σ 0 (nerveEquiv.symm j), (Δ[1] : SSet.{u}).σ 0 v₁) :
          ((Δ[1] : SSet.{u}) ⊗ (nerve J ⊗ Δ[1])) _⦋1⦌) =
      ComposableArrows.mk₁ (c.π.app j) := by
  exact ComposableArrows.ext₁ rfl rfl <| by
    change (𝟙 _ ≫ c.π.app j) ≫ P.map (𝟙 j) = 𝟙 _ ≫ c.π.app j ≫ 𝟙 _
    simp only [P.map_id, Category.comp_id, Category.id_comp]

end Cyl

section ConeLimit

variable {J : Type u}
  [SmallCategory J]
  {P : J ⥤ C}

/-- A vertex of the cone space of `N P` read as an ordinary cone over `P` in `C`. -/
def coneOf
    (x : (coneSpace (nerveMap P)) _⦋0⦌) :
    Cone P where
  pt := nerveEquiv (coneApex x)
  π :=
    { app := fun j => nerve.homEquiv (legEdgeAt x (nerveEquiv.symm j))
      naturality := fun j j' g => by
        have follow := legEdge_comm' x
          (nerve.edgeMk g).edge (nerve.edgeMk g).src_eq (nerve.edgeMk g).tgt_eq
          ((nerve.edgeMk g).map (nerveMap P)) rfl
        refine Eq.trans (Category.id_comp _) ?_
        exact follow.symm.trans
          (congrArg (nerve.homEquiv (legEdgeAt x (nerveEquiv.symm j)) ≫ ·)
            (nerve.homEquiv_edgeMk_map_nerveMap g P)) }

theorem coneApex_eq
    (x : (coneSpace (nerveMap P)) _⦋0⦌) :
    coneApex x =
      nerveEquiv.symm (coneOf x).pt :=
  (nerveEquiv.symm_apply_apply (coneApex x)).symm

/-- If the ordinary cone over `P` read off from a vertex of the cone space of `N P` is a limit
cone in `C`, then that vertex is a limit cone of `N P`. -/
theorem isLimitCone_of_isLimit
    (x : (coneSpace (nerveMap P)) _⦋0⦌)
    (hx : IsLimit (coneOf x)) :
    IsLimitCone x := by
  have sep : ESep (coneSpace (nerveMap P)) :=
    esep_pullback _ _
      (esep_ihom _ (esep_sHom _ (esep_nerve C)))
      (esep_nerve C)
  -- the legs determine the apex edge, which determines the edge
  have unique : ∀ z, ∀ a b : (coneSpace (nerveMap P)).Edge z x, a = b := by
    intro z a b
    have onApex : nerve.homEquiv (apexEdge a) = nerve.homEquiv (apexEdge b) :=
      hx.hom_ext fun j =>
        (apex_comm a (nerveEquiv.symm j)).trans (apex_comm b (nerveEquiv.symm j)).symm
    exact coneSpace_edge_ext a b (congrArg Edge.edge (nerve.homEquiv.injective onApex))
  -- the universal property of the limit yields an edge
  have inhabited : ∀ z, Nonempty ((coneSpace (nerveMap P)).Edge z x) := by
    intro z
    let m : (coneOf z).pt ⟶ (coneOf x).pt := hx.lift (coneOf z)
    refine ⟨Edge.mk (cylEdge (coneOf x) m) ?_ ?_⟩
    · apply vertex_ext
      · rw [apex_δ_cylEdge, coneApex_eq z]
        exact ComposableArrows.ext₀ rfl
      · intro s
        obtain ⟨j, rfl⟩ := nerveEquiv.symm.surjective s
        refine (congrArg
          (fun F => F.app _
            ((ι₁, (nerve J).σ 0 (nerveEquiv.symm j), t₁) :
              ((Δ[1] : SSet.{u}) ⊗ (nerve J ⊗ Δ[0])) _⦋1⦌))
          (legs_δ_cylEdge (coneOf x) m 1)).trans ?_
        change (cylMap (coneOf x) m).app _
          (ι₁, (nerve J).σ 0 (nerveEquiv.symm j),
            (SSet.stdSimplex.map (SimplexCategory.δ 1)).app _ t₁) = _
        rw [map_δ₁_t₁, cylMap_leg₀,
          edge_eq_mk₁ (legEdgeAt z (nerveEquiv.symm j)), hx.fac]
        rfl
    · apply vertex_ext
      · rw [apex_δ_cylEdge, coneApex_eq x]
        exact ComposableArrows.ext₀ rfl
      · intro s
        obtain ⟨j, rfl⟩ := nerveEquiv.symm.surjective s
        refine (congrArg
          (fun F => F.app _
            ((ι₁, (nerve J).σ 0 (nerveEquiv.symm j), t₁) :
              ((Δ[1] : SSet.{u}) ⊗ (nerve J ⊗ Δ[0])) _⦋1⦌))
          (legs_δ_cylEdge (coneOf x) m 0)).trans ?_
        change (cylMap (coneOf x) m).app _
          (ι₁, (nerve J).σ 0 (nerveEquiv.symm j),
            (SSet.stdSimplex.map (SimplexCategory.δ 0)).app _ t₁) = _
        rw [map_δ₀_t₁, cylMap_leg₁,
          edge_eq_mk₁ (legEdgeAt x (nerveEquiv.symm j))]
        rfl
  exact isHomTerminal_of_esep sep x unique inhabited

end ConeLimit

section CartesianSquare

variable {C : Type u}
  [SmallCategory C]

/-- If `o` is a zero object of `C`, the vertex of `N C` it defines is a zero vertex. -/
theorem isZeroVertex_nerve
    {o : C} (ho : IsZero o) :
    IsZeroVertex (nerve C)
      (nerveEquiv.symm o) := by
  have sep := esep_nerve C
  refine ⟨?_, ?_⟩
  · intro w
    exact triv
      (sub_homSpace sep _ w fun p q => nerve.homEquiv.injective (ho.eq_of_src _ _))
      (homSpacePoint (nerve.homEquiv.symm (ho.to_ _)))
  · refine isHomTerminal_of_esep sep _ (fun w p q => ?_) (fun w => ?_)
    · exact nerve.homEquiv.injective (ho.eq_of_tgt _ _)
    · exact ⟨nerve.homEquiv.symm (ho.from_ _)⟩

/-- The indexing shape of a cartesian square: subsets of `Fin 2` other than `∅`. -/
abbrev nonemptySq : Set (ULift.{u} (Finset (Fin 2))) := {S | S.down.Nonempty}

/-- The initial corner `∅` of a square, where the cone point sits. -/
abbrev emptySq :
    ULift.{u} (Finset (Fin 2)) :=
  ⟨∅⟩

/-- The corner `∅` is below each nonempty subset. -/
theorem empty_le_sq : ∀ U ∈ nonemptySq.{u}, emptySq ≤ U := by
  intro S _
  exact Finset.empty_subset S.down

/-- Nonempty subsets, included into all subsets, as a functor. -/
abbrev inclSq :
    nonemptySq.{u} ⥤
      ULift.{u} (Finset (Fin 2)) :=
  Monotone.functor (f := Subtype.val) fun _ _ hle ↦ hle

/-- A square `Q : P(Fin 2) ⥤ A` seen as a cone with apex `Q ∅` over its restriction to the
nonempty subsets. -/
def sqCone
    {A : Type*} [Category A]
    (Q : ULift.{u} (Finset (Fin 2)) ⥤ A) :
    Cone (inclSq ⋙ Q) where
  pt := Q.obj emptySq
  π :=
    { app := fun S => Q.map (homOfLE (empty_le_sq S.1 S.2))
      naturality := fun S T g => by
        exact (Category.id_comp _).trans
          (Q.map_comp (homOfLE (empty_le_sq S.1 S.2)) (inclSq.map g)) }

/-- Being a limit transfers to any cone whose apex and legs, compared as arrows, agree with those
of a limit cone. -/
def isLimit_of_arrow_eq
    {I : Type u} [SmallCategory I]
    {R : I ⥤ C} {s t : Cone R}
    (hs : IsLimit s)
    (apexEq : t.pt = s.pt)
    (legEq : ∀ i, Arrow.mk (t.π.app i) = Arrow.mk (s.π.app i)) :
    IsLimit t := by
  obtain ⟨apex, legs⟩ := t
  subst apexEq
  obtain rfl : legs = s.π := by
    refine NatTrans.ext (funext fun i => ?_)
    exact (Arrow.mk_inj _ _).1 (legEq i)
  exact hs

/-- Conjugating by `eqToHom` of equalities `a = a` and `b = b` does not change a morphism. -/
theorem eq_eqToHom
    {a b : C} {p q : a ⟶ b}
    (ha : a = a) (hb : b = b) (hpq : p = q) :
    p = eqToHom ha ≫ q ≫ eqToHom hb :=
  hpq.trans (by simp)

/-- The nerve of a square `Q : P(Fin 2) ⥤ C` is a cartesian square of `N C` as soon as the cone
of `Q` at `∅` is a limit. -/
theorem isCartesianCube_nerveMap
    (Q : ULift.{u} (Finset (Fin 2)) ⥤ C)
    (hQ : IsLimit (sqCone Q)) :
    IsCartesianCube (nerveMap Q) := by
  let K : (Δ[1] : SSet.{u}) ⊗
      (nerve nonemptySq.{u} ⊗ Δ[0]) ⟶ nerve C :=
    ((Δ[1] : SSet.{u}) ◁ fst _ _) ≫
      prodNerveMap (coneShape _ _ empty_le_sq) ≫
        nerveMap Q
  -- At the end `0` the map is constant at the apex.
  have start :
      ((const v₀ : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ▷ (nerve nonemptySq.{u} ⊗ Δ[0])) ≫ K =
        snd _ _ ≫ snd _ _ ≫
          SSet.yonedaEquiv.symm (nerveEquiv.symm (Q.obj emptySq)) := by
    apply esep_nerve C
    rintro ⟨a, b, c⟩
    refine ComposableArrows.ext₁ rfl rfl
      (eq_eqToHom _ _ ?_)
    exact ((congrArg Q.map (Subsingleton.elim _ (𝟙 _))).trans
      (Q.map_id _)).trans rfl
  -- At the end `1` it is the restricted diagram.
  have finish :
      ((const v₁ : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ▷ (nerve nonemptySq.{u} ⊗ Δ[0])) ≫ K =
        snd _ _ ≫ fst _ _ ≫
          nerveMap (inclSq ⋙ Q) := by
    apply esep_nerve C
    rintro ⟨a, b, c⟩
    exact ComposableArrows.ext₁ rfl rfl
      (eq_eqToHom _ _ rfl)
  let vtx : (coneSpace (nerveMap (inclSq ⋙ Q))) _⦋0⦌ :=
    mkSimplex K (nerveEquiv.symm (Q.obj emptySq)) start finish
  have hapex : coneApex vtx = nerveEquiv.symm (Q.obj emptySq) := apex_mkSimplex K _ start finish
  have hlegs : simplexLegs vtx = K := simplexLegs_mkSimplex K _ start finish
  refine ⟨vtx, hapex.trans (ComposableArrows.ext₀ rfl), ?_, ?_⟩
  · show ((Δ[1] : SSet.{u}) ◁
        lift (𝟙 _) (stdSimplex.isTerminalObj₀.from _)) ≫
      simplexLegs vtx = _
    rw [hlegs, ← Category.assoc,
      ← MonoidalCategory.whiskerLeft_comp, lift_fst, MonoidalCategory.whiskerLeft_id,
      Category.id_comp]
  · refine isLimitCone_of_isLimit
      (P := inclSq ⋙ Q) vtx ?_
    refine isLimit_of_arrow_eq hQ ?_ fun i => ?_
    · show nerveEquiv (coneApex vtx) = _
      rw [hapex]
      exact Equiv.apply_symm_apply _ _
    · -- Both legs at `i` are the value of `K` on the same edge.
      have atK :
          ComposableArrows.mk₁ (nerve.homEquiv (legEdgeAt vtx (nerveEquiv.symm i))) =
            K.app _
              ((ι₁, ((nerve _).σ 0 (nerveEquiv.symm i), t₁)) :
                ((Δ[1] : SSet.{u}) ⊗
                  (nerve nonemptySq.{u} ⊗ Δ[0])) _⦋1⦌) :=
        (edge_eq_mk₁ _).symm.trans
          (congrArg
            (fun L => L.app _
              ((ι₁, ((nerve _).σ 0 (nerveEquiv.symm i), t₁)) :
                ((Δ[1] : SSet.{u}) ⊗
                  (nerve nonemptySq.{u} ⊗ Δ[0])) _⦋1⦌))
            hlegs)
      have atQ :
          K.app _
              ((ι₁, ((nerve _).σ 0 (nerveEquiv.symm i), t₁)) :
                ((Δ[1] : SSet.{u}) ⊗
                  (nerve nonemptySq.{u} ⊗ Δ[0])) _⦋1⦌) =
            ComposableArrows.mk₁ ((sqCone Q).π.app i) :=
        ComposableArrows.ext₁ rfl rfl
          (eq_eqToHom _ _ rfl)
      exact congrArg (fun B : ComposableArrows C 1 => Arrow.mk (B.map' 0 1)) (atK.trans atQ)

end CartesianSquare

section Family

variable {M : Type u} [SmallCategory M]
  {B : Type u} [SmallCategory B]

/-- The comparison `N J × N K ⟶ N (J × K)`, pairing chains. -/
def pairNerve
    (J : Type u) [SmallCategory J]
    (K : Type u) [SmallCategory K] :
    nerve J ⊗ nerve K ⟶
      nerve (J × K) where
  app _ := ↾fun p => p.1.prod' p.2
  naturality _ _ _ := rfl

/-- A functor `B ⥤ (P(Fin 2) ⥤ M)` gives a family of squares `N B ⟶ Fun(□², N M)`. -/
def familySquare
    (Q : B ⥤ (ULift.{u} (Finset (Fin 2)) ⥤ M)) :
    nerve B ⟶
      (ihom (cube 2)).obj (nerve M) :=
  curry
    (pairNerve _ B ≫
      nerveMap (Functor.uncurry.obj Q.flip))

/-- Evaluating the family at a vertex `b` yields the nerve of the square `Q b`. -/
theorem homOfVertex_familySquare
    (Q : B ⥤ (ULift.{u} (Finset (Fin 2)) ⥤ M))
    (b : (nerve B) _⦋0⦌) :
    homOfVertex ((familySquare Q).app _ b) =
      nerveMap (Q.obj (nerveEquiv b)) := by
  have still : ∀ (i : Fin 1) (g : i ⟶ i), b.map g = 𝟙 _ := by
    intro i g
    exact (congrArg b.map (Subsingleton.elim g (𝟙 _))).trans (b.map_id _)
  rw [homOfVertex, yonedaEquiv_symm_app_eq,
    familySquare, uncurry_natural_left,
    uncurry_curry]
  apply esep_nerve M
  intro τ
  refine ComposableArrows.ext₁ rfl rfl
    (eq_eqToHom _ _ ?_)
  change (Q.flip.map _).app _ ≫
    (Q.flip.obj _).map (b.map _) = _
  erw [still, CategoryTheory.Functor.map_id,
    Category.comp_id]
  rfl

/-- Suppose every square of a functor `B ⥤ (P(Fin 2) ⥤ M)` is a limit and has a zero object at the
corner `{1}`. Then these squares are fibre squares for the family of edges `{0} ⊆ {0, 1}`. -/
def fiberSquaresOfFamily
    (Q : B ⥤ (ULift.{u} (Finset (Fin 2)) ⥤ M))
    (lims : ∀ b, IsLimit (sqCone (Q.obj b)))
    (zeros : ∀ b, IsZero ((Q.obj b).obj ⟨{1}⟩)) :
    FiberSquares
      (familySquare Q ≫
        (MonoidalClosed.pre squareEdgeIncl.{u}).app (nerve M)) where
  square := familySquare Q
  edge_eq := rfl
  isFiber b := by
    have corner :
        (nerveMap (Q.obj (nerveEquiv b))).app (op ⦋0⦌)
            (nerveEquiv.symm
              (⟨{1}⟩ : ULift.{u} (Finset (Fin 2)))) =
          nerveEquiv.symm
            ((Q.obj (nerveEquiv b)).obj ⟨{1}⟩) :=
      ComposableArrows.ext₀ rfl
    rw [homOfVertex_familySquare]
    refine ⟨isCartesianCube_nerveMap _ (lims _), ?_⟩
    rw [corner]
    exact isZeroVertex_nerve (zeros _)

end Family

section SquareZero

/-- The endofunctor of `Mod_ℚ` sending `V` to `ℚ × V`. -/
def sqzF :
    ModuleCat.{0} ℚ ⥤
      ModuleCat.{0} ℚ where
  obj W := ModuleCat.of ℚ (ℚ × W)
  map g := ModuleCat.ofHom (LinearMap.prodMap LinearMap.id g.hom)

/-- The endofunctor with constant value `0`. -/
abbrev zeroF :
    ModuleCat.{0} ℚ ⥤ ModuleCat.{0} ℚ :=
  (Functor.const _).obj (ModuleCat.of ℚ PUnit)

/-- The endofunctor with constant value `ℚ`. -/
abbrev unitF :
    ModuleCat.{0} ℚ ⥤ ModuleCat.{0} ℚ :=
  (Functor.const _).obj (ModuleCat.of ℚ ℚ)

/-- The zero map `V ⟶ 0`, naturally in `V`. -/
def toZeroT : 𝟭 _ ⟶ zeroF where
  app _ := 0

/-- The first projection `ε : ℚ × V ⟶ ℚ`, which is the augmentation. -/
def epsT : sqzF ⟶ unitF where
  app W := ModuleCat.ofHom (LinearMap.fst ℚ ℚ W)

/-- The inclusion `v ↦ (0, v)` of `V` in `ℚ × V`. -/
def inrT : 𝟭 _ ⟶ sqzF where
  app W := ModuleCat.ofHom (LinearMap.inr ℚ ℚ W)

/-- The zero map `0 ⟶ ℚ`. -/
def zeroUnitT :
    zeroF ⟶ unitF where
  app _ := 0

/-- The commutative square with sides `V ⟶ ℚ × V ⟶ ℚ` and `V ⟶ 0 ⟶ ℚ`, encoded as an arrow
between arrows of endofunctors. -/
def sqzArrows :
    ComposableArrows
      (ComposableArrows (ModuleCat.{0} ℚ ⥤ ModuleCat.{0} ℚ) 1) 1 :=
  ComposableArrows.mk₁
    (ComposableArrows.homMk₁
      (F := .mk₁ toZeroT) (G := .mk₁ epsT)
      inrT zeroUnitT
      (NatTrans.ext (funext fun _ => by ext; rfl)))

/-- The indicator `S ↦ [k ∈ S]` preserves order. -/
theorem mem_indicator_mono
    (k : Fin 2) :
    Monotone fun S : ULift.{1} (Finset (Fin 2)) =>
      if k ∈ S.down then (1 : Fin 2) else 0 := by
  intro S T hST
  dsimp only
  split_ifs with hS hT hT
  · exact le_refl _
  · exact absurd (hST hS) hT
  · exact Fin.zero_le _
  · exact le_refl _

/-- The coordinates `([0 ∈ U], [1 ∈ U])` of a subset `U`. -/
def sqCoord :
    ULift.{1} (Finset (Fin 2)) ⥤
      Fin 2 × Fin 2 :=
  (mem_indicator_mono 0).functor.prod'
    (mem_indicator_mono 1).functor

/-- The square with sides `V ⟶ ℚ × V ⟶ ℚ` and `V ⟶ 0 ⟶ ℚ`, indexed by subsets of `Fin 2` and
functorial in `V`. -/
def sqzSquare :
    ULift.{1} (Finset (Fin 2)) ⥤
      (ModuleCat.{0} ℚ ⥤ ModuleCat.{0} ℚ) :=
  sqCoord ⋙
    Functor.uncurry.obj sqzArrows

/-- `{0}`, as a nonempty subset. -/
abbrev sqU0 :
    nonemptySq.{1} :=
  ⟨⟨{0}⟩, Finset.singleton_nonempty 0⟩

/-- `{1}`, as a nonempty subset. -/
abbrev sqU1 :
    nonemptySq.{1} :=
  ⟨⟨{1}⟩, Finset.singleton_nonempty 1⟩

/-- `{0, 1}`, as a nonempty subset. -/
abbrev sqU01 :
    nonemptySq.{1} :=
  ⟨⟨Finset.univ⟩, Finset.univ_nonempty⟩

/-- Along `∅ ⊆ {0}` the square is the inclusion `w ↦ (0, w)`. -/
theorem sqz_leg0
    (W : ModuleCat.{0} ℚ) (w : W) :
    ((sqCone (sqzSquare.flip.obj W)).π.app sqU0).hom w =
      ((0 : ℚ), w) :=
  rfl

/-- Along `{0} ⊆ {0, 1}` the square is the augmentation `ε`, the first projection. -/
theorem sqz_eps
    (W : ModuleCat.{0} ℚ) (y : ℚ × W) :
    ((sqzSquare.flip.obj W).map
        (homOfLE
          (show sqU0.1 ≤ sqU01.1 from
            Finset.subset_univ _))).hom y =
      y.1 :=
  rfl

/-- Along `{1} ⊆ {0, 1}` the square is the zero map `0 ⟶ ℚ`. -/
theorem sqz_zero
    (W : ModuleCat.{0} ℚ) (y : PUnit.{1}) :
    ((sqzSquare.flip.obj W).map
        (homOfLE
          (show sqU1.1 ≤ sqU01.1 from
            Finset.subset_univ _))).hom y =
      0 :=
  rfl

/-- The square is a limit in `Mod_ℚ`; that is, `ε : ℚ × W ⟶ ℚ` has fibre `W`. -/
def isLimitSqz
    (W : ModuleCat.{0} ℚ) :
    IsLimit (sqCone (sqzSquare.flip.obj W)) where
  lift c :=
    ModuleCat.ofHom
      ((LinearMap.snd ℚ ℚ W).comp (c.π.app sqU0).hom)
  fac c j := by
    -- The `ℚ`-component of the leg at `{0}` vanishes, since it factors through `0`.
    have vanish (x : c.pt) : ((c.π.app sqU0).hom x).1 = 0 := by
      have via0 := congrArg (fun g => g.hom x)
        (c.w (homOfLE
          (show sqU0.1 ≤ sqU01.1 from Finset.subset_univ _)))
      have via1 := congrArg (fun g => g.hom x)
        (c.w (homOfLE
          (show sqU1.1 ≤ sqU01.1 from Finset.subset_univ _)))
      exact via0.trans via1.symm
    have base :
        ModuleCat.ofHom ((LinearMap.snd ℚ ℚ W).comp (c.π.app sqU0).hom) ≫
            (sqCone (sqzSquare.flip.obj W)).π.app sqU0 =
          c.π.app sqU0 := by
      ext x
      exact Prod.ext (vanish x).symm rfl
    obtain ⟨⟨S⟩, hS⟩ := j
    by_cases m0 : (0 : Fin 2) ∈ S
    · -- The leg at `S` factors through the one at `{0}`.
      have g : sqU0 ⟶ ⟨⟨S⟩, hS⟩ := homOfLE (Finset.singleton_subset_iff.2 m0)
      rw [← (sqCone (sqzSquare.flip.obj W)).w g, ← c.w g]
      exact (Category.assoc _ _ _).symm
        |>.trans (congrArg (· ≫ (inclSq ⋙ sqzSquare.flip.obj W).map g) base)
    · -- Otherwise `S = {1}`, where the square is zero.
      have m1 : (1 : Fin 2) ∈ S := by
        obtain ⟨b, hb⟩ := hS
        fin_cases b
        · exact absurd hb m0
        · exact hb
      have hS1 : S = {1} := by
        ext i
        fin_cases i <;> simp [m0, m1]
      subst hS1
      ext x
      exact Subsingleton.elim (α := PUnit.{1}) _ _
  uniq c m hm := by
    ext x
    exact congrArg (fun g : c.pt ⟶ ModuleCat.of ℚ (ℚ × W) => (g.hom x).2) (hm sqU0)

/-- A small-category model of `Mod_ℚ`, one universe up. -/
abbrev ModQ : Type 1 :=
  AsSmall.{1} (ModuleCat.{0} ℚ)

/-- The family over `Mod_ℚ` of trivial square-zero extensions: `V` goes to the square with sides
`V ⟶ ℚ × V ⟶ ℚ` and `V ⟶ 0 ⟶ ℚ`. -/
def sqzFamily :
    ModQ ⥤
      (ULift.{1} (Finset (Fin 2)) ⥤ ModQ) :=
  AsSmall.down ⋙
    sqzSquare.flip ⋙
      (Functor.whiskeringRight _ _ _).obj AsSmall.up

/-- Every member of `sqzFamily` is a limit square. -/
def isLimitSqzFamily
    (W : ModQ) :
    IsLimit (sqCone (sqzFamily.obj W)) :=
  isLimitOfPreserves
    (AsSmall.equiv : ModuleCat.{0} ℚ ≌ ModQ).functor
    (isLimitSqz (AsSmall.down.obj W))

/-- Every member of `sqzFamily` has a zero object at the corner `{1}`. -/
theorem isZero_sqzFamily
    (W : ModQ) :
    IsZero ((sqzFamily.obj W).obj ⟨{1}⟩) :=
  IsZero.of_full_of_faithful_of_isZero
    (AsSmall.equiv : ModuleCat.{0} ℚ ≌ ModQ).inverse
    ((sqzFamily.obj W).obj ⟨{1}⟩)
    (ModuleCat.isZero_of_subsingleton (ModuleCat.of ℚ PUnit))

/-- Over `N(Mod_ℚ)`, the trivial square-zero extensions have augmentations `ε : ℚ ⊕ V ⟶ ℚ`, and
these are their fibre squares, exhibiting each `V` as the fibre of `ε`
(Lurie, DAG X, Notation 4.0.5).
Catalogue: ht-not-the-augmentation-ideal-functor-m. -/
def trivialExtFiberSquares :
    FiberSquares
      (familySquare sqzFamily ≫
        (MonoidalClosed.pre squareEdgeIncl.{1}).app (nerve ModQ)) :=
  fiberSquaresOfFamily sqzFamily
    isLimitSqzFamily
    isZero_sqzFamily

end SquareZero

end HT.Witnesses.AlgebraicTopology.Quasicategory.FormalModuli.Basic
