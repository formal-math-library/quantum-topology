import Canon.AlgebraicGeometry.Spectral.AbelianVariety.Biextension
import Canon.Lemmas.InfinityCat.CoreflectionFibre
import Canon.Lemmas.InfinityCat.FunctorSmallColimits
import Canon.Lemmas.InfinityCat.PrRLimits.ArrowNaturality

/-!
# Simplices and edges for a pairing of abelian varieties

A pairing `ν` of the functors of points of two abelian varieties `X` and `Y` over all stacks, with
values in the Picard spaces, takes the maps `x : Z → X` and `y : Z → Y` to a line bundle on `Z`.
-/

universe w u

open CategoryTheory Limits Opposite MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Simplicial SSet

noncomputable section

namespace ComplementaryLemmas.Spectral.PairingAddition

section

variable {A A' B : SSet.{w}} {f : A ⟶ B} {g : A' ⟶ B}

/-- Simplices with one image give a simplex of the fibre product. -/
theorem exists_pullback_simplex {n : ℕ} {a : A _⦋n⦌} {a' : A' _⦋n⦌} (h : f.app _ a = g.app _ a') :
    ∃ p : (pullback f g) _⦋n⦌,
      (pullback.fst f g).app _ p = a ∧ (pullback.snd f g).app _ p = a' := by
  refine ⟨yonedaEquiv (pullback.lift (yonedaEquiv.symm a) (yonedaEquiv.symm a') ?_), ?_, ?_⟩
  · apply yonedaEquiv.injective
    rw [yonedaEquiv_comp, yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply, h]
  · rw [← yonedaEquiv_comp, pullback.lift_fst, Equiv.apply_symm_apply]
  · rw [← yonedaEquiv_comp, pullback.lift_snd, Equiv.apply_symm_apply]

/-- A simplex of a fibre product is determined by its two parts. -/
theorem pullback_simplex_ext {n : ℕ} {p q : (pullback f g) _⦋n⦌}
    (h : (pullback.fst f g).app _ p = (pullback.fst f g).app _ q)
    (h' : (pullback.snd f g).app _ p = (pullback.snd f g).app _ q) : p = q := by
  apply yonedaEquiv.symm.injective
  apply pullback.hom_ext
  · apply yonedaEquiv.injective
    rw [yonedaEquiv_comp, yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply, h]
  · apply yonedaEquiv.injective
    rw [yonedaEquiv_comp, yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply, h']

/-- Edges with one image give an edge of the fibre product. -/
theorem exists_pullback_edge {p q : (pullback f g) _⦋0⦌}
    (e : Edge ((pullback.fst f g).app _ p) ((pullback.fst f g).app _ q))
    (e' : Edge ((pullback.snd f g).app _ p) ((pullback.snd f g).app _ q))
    (h : f.app _ e.edge = g.app _ e'.edge) : ∃ ε : Edge p q,
      (pullback.fst f g).app _ ε.edge = e.edge ∧ (pullback.snd f g).app _ ε.edge = e'.edge := by
  obtain ⟨ε, h₁, h₂⟩ := exists_pullback_simplex h
  refine ⟨Edge.mk ε (pullback_simplex_ext ?_ ?_) (pullback_simplex_ext ?_ ?_), h₁, h₂⟩
  · rw [δ_naturality_apply, h₁, e.src_eq]
  · rw [δ_naturality_apply, h₂, e'.src_eq]
  · rw [δ_naturality_apply, h₁, e.tgt_eq]
  · rw [δ_naturality_apply, h₂, e'.tgt_eq]

end

variable {D : SSet.{w}}

/-- A commuting triangle `Z → P → Q` as an edge between twisted arrows `Z → P` and `Z → Q`. -/
theorem exists_twisted_edge {Z P Q : D _⦋0⦌} {a : Edge Z P} {b : Edge P Q} {c : Edge Z Q}
    (t : Edge.CompStruct a b c) :
    ∃ e : Edge (X := edgewiseSubdivision.obj D) a.edge c.edge,
      D.twistedDiagonal.app _ e.edge =
        ((Edge.id (X := D.op) (opObjEquiv.symm Z)).edge, b.edge) := by
  have key {n : ℕ} (i : ⦋n⦌ ⟶ ⦋3⦌) (j : ⦋n⦌ ⟶ ⦋2⦌) (h : i ≫ SimplexCategory.σ (0 : Fin 3) = j) :
      D.map i.op (D.σ 0 t.simplex) = D.map j.op t.simplex :=
    (Functor.map_comp_apply D (SimplexCategory.σ (0 : Fin 3)).op i.op t.simplex).symm.trans
      (congrArg (fun f => D.map f.op t.simplex) h)
  refine ⟨Edge.mk (D.σ 0 t.simplex) ?_ ?_, ?_⟩
  · refine (key (SimplexCategory.edgewise.map (SimplexCategory.δ (1 : Fin 2))) _ ?_).trans t.d₂
    ext i
    fin_cases i <;> rfl
  · refine (key (SimplexCategory.edgewise.map (SimplexCategory.δ (0 : Fin 2))) _ ?_).trans t.d₁
    ext i
    fin_cases i <;> rfl
  · refine Prod.ext ?_ ?_
    · refine (key (AugmentedSimplexCategory.inl' ⦋1⦌ ⦋1⦌)
        (SimplexCategory.σ (0 : Fin 1) ≫ SimplexCategory.δ (1 : Fin 2) ≫
          SimplexCategory.δ (2 : Fin 3)) ?_).trans ?_
      · ext i
        fin_cases i <;> rfl
      · have h : D.δ 1 (D.δ 2 t.simplex) = Z := (congrArg (D.δ 1) t.d₂).trans a.src_eq
        rw [op_comp, op_comp, Functor.map_comp_apply, Functor.map_comp_apply]
        exact (congrArg (D.σ 0) h).trans (op_σ (X := D) (0 : Fin 1) (opObjEquiv.symm Z)).symm
    · refine (key (AugmentedSimplexCategory.inr' ⦋1⦌ ⦋1⦌) (SimplexCategory.δ (0 : Fin 3)) ?_).trans
        t.d₀
      ext i
      fin_cases i <;> rfl

open InfinityCat Truncated.HomotopyCategory in
/-- An edge between objects under `x` is a commutative triangle in the homotopy category. -/
theorem homMk_under_comp [D.Quasicategory] {x : D _⦋0⦌} {v w : (altSliceUnder x) _⦋0⦌}
    (ε : Edge v w) {P Q : D _⦋0⦌} {a : Edge x P} {b : Edge P Q} {c : Edge x Q}
    (ha : a.edge = SSet.yonedaEquiv (altSliceUnder.edge v))
    (hb : b.edge = (altSlice.forget _).app _ ε.edge)
    (hc : c.edge = SSet.yonedaEquiv (altSliceUnder.edge w)) :
    homMk a.toTruncated ≫ homMk b.toTruncated = homMk c.toTruncated := by
  obtain ⟨G, h, hG⟩ := altSliceUnder.exists_mk_eq (𝟙 (altSliceUnder x))
  have hedge (z : (altSliceUnder x) _⦋0⦌) : SSet.yonedaEquiv (altSliceUnder.edge z) =
      ((LocalizationExistence.pairEdge (Edge.id z) intervalEdge).map G).edge := by
    have := altSliceUnder.edge_mk G h z
    rw [hG] at this
    exact (congrArg SSet.yonedaEquiv this).trans (congrArg (fun φ : ⦋1⦌ ⟶ ⦋0⦌ =>
      G.app _ ((altSliceUnder x).map φ.op z, SSet.yonedaEquiv (𝟙 Δ[1]))) (Subsingleton.elim _ _))
  have key := HoCat.square_congr (a' := Edge.id x) (b' := c) (c' := a) (d' := b)
    (LocalizationExistence.homMk_square G ε intervalEdge) ?_ ((hedge w).symm.trans hc.symm)
      ((hedge v).symm.trans ha.symm) ?_
  · exact key.symm.trans ((congrArg (· ≫ _) (homMk_id _)).trans (Category.id_comp _))
  · refine Eq.trans ?_ ((congrArg (fun φ : altSliceUnder x ⟶ D => φ.app _ ε.edge) h).trans ?_)
    · exact congrArg (fun t => G.app _ (ε.edge, t)) (SSet.stdSimplex.ext _ _ fun _ => rfl)
    · exact congrArg (fun φ : ⦋1⦌ ⟶ ⦋0⦌ => D.map φ.op x) (Subsingleton.elim _ _)
  · have := congrArg (fun φ : altSliceUnder x ⟶ D => φ.app _ ε.edge) (altSliceUnder.mk_forget G h)
    rw [hG, Category.id_comp] at this
    exact Eq.trans (congrArg (fun t => G.app _ (ε.edge, t)) (SSet.stdSimplex.ext _ _ fun _ => rfl))
      (this.symm.trans hb.symm)

/-- The twisted diagonal takes an arrow to its source and its target. -/
theorem twistedDiagonal_app_edge {Z P : D _⦋0⦌} (x : Edge Z P) :
    D.twistedDiagonal.app (op ⦋0⦌) x.edge = (opObjEquiv.symm Z, P) := by
  refine Prod.ext ?_ ?_
  · refine Eq.trans (congrArg (fun f : ⦋0⦌ ⟶ ⦋1⦌ => D.map f.op x.edge) ?_) x.src_eq
    ext i
    fin_cases i
    rfl
  · refine Eq.trans (congrArg (fun f : ⦋0⦌ ⟶ ⦋1⦌ => D.map f.op x.edge) ?_) x.tgt_eq
    ext i
    fin_cases i
    rfl

section

open AlgebraicGeometry.Spectral

variable {M M' : nerve (AsSmall.{w} FinBasedSet.Skel) ⟶ D}

/-- The finite pointed set `⟨1⟩`. -/
abbrev one : FinBasedSet.Skel := (1 : ℕ)

/-- The finite pointed set `⟨2⟩`. -/
abbrev two : FinBasedSet.Skel := (2 : ℕ)

/-- The object `⟨n⟩` of the nerve of finite pointed sets. -/
abbrev finObj (n : FinBasedSet.Skel) : (nerve (AsSmall.{w} FinBasedSet.Skel)) _⦋0⦌ :=
  nerveEquiv.symm (AsSmall.up.obj n)

/-- A map `⟨m⟩ → ⟨n⟩` as an edge of the nerve of finite pointed sets. -/
abbrev finMap {m n : FinBasedSet.Skel} (φ : m ⟶ n) : Edge (finObj.{w} m) (finObj n) :=
  nerve.edgeMk (AsSmall.up.map φ)

/-- A map `Z → M⟨n⟩` as a point of the functor of maps to `M`. -/
theorem exists_mapsTo_vertex {Z : D _⦋0⦌} {n : FinBasedSet.Skel} (x : Edge Z (M.app _ (finObj n))) :
    ∃ v : (pullback D.twistedDiagonal (D.op ◁ M)) _⦋0⦌,
      (pullback.fst D.twistedDiagonal _).app _ v = x.edge ∧
        (mapsTo M).app _ v = (opObjEquiv.symm Z, finObj n) := by
  refine exists_pullback_simplex ((twistedDiagonal_app_edge x).trans ?_)
  rfl

/-- The edge of points of the functor of maps to `M` along `⟨m⟩ → ⟨n⟩`. -/
theorem exists_mapsTo_edge {Z : D _⦋0⦌} {m n : FinBasedSet.Skel} (φ : m ⟶ n)
    {x : Edge Z (M.app _ (finObj m))} {y : Edge Z (M.app _ (finObj n))}
    (t : Edge.CompStruct x ((finMap φ).map M) y)
    {v w : (pullback D.twistedDiagonal (D.op ◁ M)) _⦋0⦌}
    (hv : (pullback.fst D.twistedDiagonal _).app _ v = x.edge)
    (hv' : (mapsTo M).app _ v = (opObjEquiv.symm Z, finObj m))
    (hw : (pullback.fst D.twistedDiagonal _).app _ w = y.edge)
    (hw' : (mapsTo M).app _ w = (opObjEquiv.symm Z, finObj n)) :
    ∃ ε : Edge v w, (mapsTo M).app _ ε.edge =
      ((Edge.id (X := D.op) (opObjEquiv.symm Z)).edge, (finMap φ).edge) := by
  obtain ⟨e, he⟩ := exists_twisted_edge t
  let e' := InfinityCat.LocalizationExistence.pairEdge (Edge.id (X := D.op) (opObjEquiv.symm Z))
    (finMap φ)
  obtain ⟨ε, -, h⟩ := exists_pullback_edge (e.ofEq hv.symm hw.symm) (e'.ofEq hv'.symm hw'.symm) he
  exact ⟨ε, h⟩

/-- `φ ∧ ⟨1⟩ = φ` on the skeleton of the finite pointed sets. -/
theorem smashSkel_map (φ : two ⟶ one) :
    FinBasedSet.smashSkel.map (X := (two, one)) (Y := (one, one)) (φ, 𝟙 one) = φ := by
  refine InducedCategory.hom_ext (ObjectProperty.hom_ext _ (Pointed.Hom.ext (funext fun x => ?_)))
  rcases x with _ | k
  · exact φ.hom.hom.map_point.symm
  · have hk : (finProdFinEquiv (m := 2) (n := 1)).symm k = (k, 0) := by
      fin_cases k <;> rfl
    change Option.bind (φ.hom.hom.toFun (some ((finProdFinEquiv (m := 2) (n := 1)).symm k).1))
      (fun a => Option.map (fun b => finProdFinEquiv (m := 1) (n := 1) (a, b))
        (some ((finProdFinEquiv (m := 2) (n := 1)).symm k).2)) = φ.hom.hom.toFun (some k)
    rw [hk]
    rcases φ.hom.hom.toFun (some k) with _ | a
    · rfl
    · exact congrArg some (Subsingleton.elim (α := Fin 1) _ _)

/-- `φ ∧ ⟨1⟩ = φ`. -/
theorem smash_one (φ : two ⟶ one) :
    finPointedSmash.{w}.app _ ((finMap φ).edge, (Edge.id (finObj one)).edge) = (finMap φ).edge := by
  refine ComposableArrows.ext₁ rfl rfl ?_
  refine Eq.trans (b := AsSmall.up.{0, 0, w}.map (FinBasedSet.smashSkel.map (X := (two, one))
    (Y := (one, one)) (φ, 𝟙 one))) rfl ?_
  refine (congrArg AsSmall.up.{0, 0, w}.map (smashSkel_map φ)).trans ?_
  exact ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- An edge of the source of a pairing that is constant in the second variable. -/
theorem exists_pairing_edge {Z : D _⦋0⦌} {m n : FinBasedSet.Skel} {φ : m ⟶ n}
    {v w : (pairingSource (mapsTo M) (mapsTo M')) _⦋0⦌}
    (ε : Edge ((pullback.fst (mapsTo M ≫ fst _ _) (mapsTo M' ≫ fst _ _)).app _ v)
      ((pullback.fst (mapsTo M ≫ fst _ _) (mapsTo M' ≫ fst _ _)).app _ w))
    (hε : (mapsTo M).app _ ε.edge = ((Edge.id (X := D.op) (opObjEquiv.symm Z)).edge,
      (finMap φ).edge))
    (h : (pullback.snd (mapsTo M ≫ fst _ _) (mapsTo M' ≫ fst _ _)).app _ v =
      (pullback.snd (mapsTo M ≫ fst _ _) (mapsTo M' ≫ fst _ _)).app _ w)
    {k : FinBasedSet.Skel} (hk : (mapsTo M').app _ ((pullback.snd (mapsTo M ≫ fst _ _)
      (mapsTo M' ≫ fst _ _)).app _ v) = (opObjEquiv.symm Z, finObj k)) :
    ∃ η : Edge v w, (pairingBase (mapsTo M) (mapsTo M')).app _ η.edge =
      ((Edge.id (X := D.op) (opObjEquiv.symm Z)).edge,
        finPointedSmash.app _ ((finMap φ).edge, (Edge.id (finObj k)).edge)) := by
  have hid : (mapsTo M').app _ ((Edge.id ((pullback.snd (mapsTo M ≫ fst _ _)
      (mapsTo M' ≫ fst _ _)).app _ v)).ofEq rfl h).edge =
      ((Edge.id (X := D.op) (opObjEquiv.symm Z)).edge, (Edge.id (finObj k)).edge) :=
    (σ_naturality_apply (mapsTo M') (0 : Fin 1) _).trans
      (congrArg ((D.op ⊗ nerve (AsSmall.{w} FinBasedSet.Skel)).σ (0 : Fin 1)) hk)
  obtain ⟨η, h₁, h₂⟩ := exists_pullback_edge ε ((Edge.id _).ofEq rfl h)
    ((congrArg Prod.fst hε).trans (congrArg Prod.fst hid).symm)
  refine ⟨η, ?_⟩
  refine Prod.ext ?_ (congrArg (finPointedSmash.app _) (Prod.ext ?_ ?_))
  · have hε' := congrArg Prod.fst hε
    exact (congrArg (fun e => ((mapsTo M).app _ e).1) h₁).trans hε'
  · exact (congrArg (fun e => ((mapsTo M).app _ e).2) h₁).trans (congrArg Prod.snd hε)
  · exact (congrArg (fun e => ((mapsTo M').app _ e).2) h₂).trans (congrArg Prod.snd hid)

end

section

open AlgebraicGeometry.Spectral Truncated.HomotopyCategory InfinityFoundations

variable {D : SSet.{u + 1}} {M M' : nerve (AsSmall.{u + 1} FinBasedSet.Skel) ⟶ D}

/-- The values of a pairing at points `(x, y)` and `(x', y)` are related as `x` and `x'` are. -/
theorem homMk_value_comp {F : D.op ⊗ nerve (AsSmall.{u + 1} FinBasedSet.Skel) ⟶ kanComplexNerve.{u}}
    (ν : CMonPairing (mapsTo M) (mapsTo M') (classifiedFibration.proj F)) {Z : D _⦋0⦌}
    {φ : two ⟶ one}
    {v w : (pairingSource (mapsTo M) (mapsTo M')) _⦋0⦌} (η : Edge v w)
    (hη : (pairingBase (mapsTo M) (mapsTo M')).app _ η.edge =
      ((Edge.id (X := D.op) (opObjEquiv.symm Z)).edge, (finMap φ).edge))
    {P Q : kanComplexNerve.{u} _⦋0⦌} {a : Edge kanComplexNerve.point P} {b : Edge P Q}
    {c : Edge kanComplexNerve.point Q}
    (ha : a.edge = yonedaEquiv (InfinityCat.altSliceUnder.edge
      ((pullback.snd F _).app _ (ν.map.app _ v))))
    (hb : b.edge = F.app _ ((Edge.id (X := D.op) (opObjEquiv.symm Z)).edge, (finMap φ).edge))
    (hc : c.edge = yonedaEquiv (InfinityCat.altSliceUnder.edge
      ((pullback.snd F _).app _ (ν.map.app _ w)))) :
    homMk a.toTruncated ≫ homMk b.toTruncated = homMk c.toTruncated := by
  have := kanComplexNerve_isQuasicategory.{u}
  refine homMk_under_comp ((η.map ν.map).map (pullback.snd F _)) ha (hb.trans ?_) hc
  have h := congrArg (fun f : pairingSource (mapsTo M) (mapsTo M') ⟶ _ => f.app _ η.edge) ν.map_proj
  have h' := congrArg (fun f : classifiedFibration F ⟶ _ => f.app _ (ν.map.app _ η.edge))
    (pullback.condition (f := F) (g := pointedSpacesProjection))
  exact (congrArg (F.app _) (h.trans hη)).symm.trans h'

end

section

open AlgebraicGeometry.Spectral Truncated.HomotopyCategory InfinityFoundations

/-- The maps of the shadow of a functor on finite pointed sets are the classes of its edges. -/
theorem segalDiagram_map {X : SSet.{u}} (M : nerve (AsSmall.{u} FinBasedSet.Skel) ⟶ X)
    {m n : FinBasedSet.Skel} (φ : m ⟶ n) :
    (segalDiagram M).map φ = homMk ((finMap φ).map M).toTruncated := rfl

/-- The value of a pairing at a point, as a map from the point to a space. -/
theorem exists_value_edge {D : SSet.{u + 1}} {M M' : nerve (AsSmall.{u + 1} FinBasedSet.Skel) ⟶ D}
    {F : D.op ⊗ nerve (AsSmall.{u + 1} FinBasedSet.Skel) ⟶ kanComplexNerve.{u}}
    (ν : CMonPairing (mapsTo M) (mapsTo M') (classifiedFibration.proj F))
    {v : (pairingSource (mapsTo M) (mapsTo M')) _⦋0⦌}
    {p : (D.op ⊗ nerve (AsSmall.{u + 1} FinBasedSet.Skel)) _⦋0⦌}
    (hv : (pairingBase (mapsTo M) (mapsTo M')).app _ v = p) :
    ∃ a : Edge kanComplexNerve.point (F.app _ p), a.edge =
      yonedaEquiv (InfinityCat.altSliceUnder.edge ((pullback.snd F _).app _ (ν.map.app _ v))) := by
  refine ⟨Edge.mk (yonedaEquiv (InfinityCat.altSliceUnder.edge _)) ?_ ?_, rfl⟩
  · exact (InfinityCat.δ_yonedaEquiv_eq_app _ 1).trans (InfinityCat.altSliceUnder.edge_app_zero _)
  · refine (InfinityCat.δ_yonedaEquiv_eq_app _ 0).trans
      ((InfinityCat.altSliceUnder.forget_app _).symm.trans ?_)
    have h := congrArg (fun f : pairingSource (mapsTo M) (mapsTo M') ⟶ _ => f.app _ v) ν.map_proj
    have h' := congrArg (fun f : classifiedFibration F ⟶ _ => f.app _ (ν.map.app _ v))
      (pullback.condition (f := F) (g := pointedSpacesProjection))
    exact h'.symm.trans (congrArg (F.app _) (h.trans hv))

end

end ComplementaryLemmas.Spectral.PairingAddition
