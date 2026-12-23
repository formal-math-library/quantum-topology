import Canon.InfinityCat.ProjectionMap
import Canon.Lemmas.InfinityCat.AdjunctionComposition
import Canon.Lemmas.InfinityCat.JoinFamiliesAdjunction
import Canon.Lemmas.InfinityCat.NerveQCat
import Canon.Lemmas.InfinityCat.TypeFamiliesPush
import Canon.Lemmas.InfinityCat.Operators.TensorTriple

/-!
# Tests of projection maps

For join-semilattices with the join as tensor product, a join-preserving map `φ` with upper
adjoint `ψ` has at `a` and `b` the projection map `ψ a ⊔ b ≤ ψ (a ⊔ φ b)`: it exists, its two
ends do not depend on the choices, and it is invertible exactly when the two elements are equal.
For the identity it is invertible; for the join `{0 < 1}² → {0 < 1}` it is not.  For the identity
functor of sets with disjoint union, which is not thin, projection maps are bijections.
-/

namespace InfinityCat.ProjectionMapSanity

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open SymmetricMonoidalInfinityCategory JoinFam

universe w

/-- In general projection maps exist at all objects, and whether they are equivalences does not
depend on the choices of tensor products. -/
theorem exists_isProjectionMap_and_iff {C D : SymmetricMonoidalInfinityCategory.{w}}
    {f : C.total ⟶ D.total} (hf : IsSymmetricMonoidalFunctor C D f)
    {G : underlyingQCat D ⟶ underlyingQCat C} (adj : Adjunction (underlyingFunctor hf) G)
    (M : (underlyingQCat D).obj _⦋0⦌) (N : (underlyingQCat C).obj _⦋0⦌) :
    (∃ (P : (underlyingQCat C).obj _⦋0⦌) (Q : (underlyingQCat D).obj _⦋0⦌)
      (d : Edge P (G.hom.app _ Q)), IsProjectionMap hf adj M N d) ∧
      ∀ (P P' : (underlyingQCat C).obj _⦋0⦌) (Q Q' : (underlyingQCat D).obj _⦋0⦌)
        (d : Edge P (G.hom.app _ Q)) (d' : Edge P' (G.hom.app _ Q')),
        IsProjectionMap hf adj M N d → IsProjectionMap hf adj M N d' →
          (IsInvertibleEdge d ↔ IsInvertibleEdge d') :=
  ⟨Operators.exists_isProjectionMap hf adj M N, fun _ _ _ _ _ _ h h' =>
    Operators.isInvertibleEdge_iff_of_isProjectionMap hf adj h h'⟩

variable {L L' : Type w} [SemilatticeSup L] [OrderBot L] [SemilatticeSup L'] [OrderBot L']

/-- An element, as an object of the underlying infinity-category. -/
noncomputable abbrev pt (a : L) : (underlyingQCat (joinCat L)).obj _⦋0⦌ :=
  ⟨ComposableArrows.mk₀ (point a), mk₀_point_mem_fibre a⟩

/-- Every object is an element. -/
theorem exists_eq_pt (z : (underlyingQCat (joinCat L)).obj _⦋0⦌) : ∃ a : L, z = pt a := by
  obtain ⟨⟨x⟩, hx⟩ := exists_of_mem_fibre_zero z.1 z.2
  refine ⟨x 0, Subtype.ext (hx.trans (congrArg ComposableArrows.mk₀ ?_))⟩
  exact congrArg (JoinFam.mk 1) (funext fun i => congrArg x (Subsingleton.elim (α := Fin 1) _ _))

/-- An inequality, as an edge between elements. -/
noncomputable def ptEdge {a b : L} (h : a ≤ b) : Edge (pt a) (pt b) :=
  Edge.mk ⟨ComposableArrows.mk₁ (pointHom h), mk₁_pointHom_mem_fibre h⟩
    (Subtype.ext (δ_one_mk₁ _)) (Subtype.ext (δ_zero_mk₁ _))

/-- An edge between elements is an inequality. -/
theorem exists_map_ι_eq {a b : L} (e : Edge (pt a) (pt b)) :
    ∃ h : a ≤ b, e.map (underlying (proj L)).ι = nerve.edgeMk (pointHom h) := by
  obtain ⟨a', b', h, he⟩ := exists_pointHom_of_mem_fibre_one e.edge.1 e.edge.2
  have h₁ := congrArg Subtype.val e.src_eq
  have h₂ := congrArg Subtype.val e.tgt_eq
  change (nerve (JoinFam L)).δ 1 e.edge.1 = _ at h₁
  change (nerve (JoinFam L)).δ 0 e.edge.1 = _ at h₂
  rw [he, δ_one_mk₁] at h₁
  rw [he, δ_zero_mk₁] at h₂
  obtain rfl := mk₀_point_eq_iff.1 h₁
  obtain rfl := mk₀_point_eq_iff.1 h₂
  exact ⟨h, Edge.ext he⟩

/-- The upper adjoint on elements. -/
theorem upperMap_pt (ψ : L' →o L) (a : L') : (upperMap ψ).hom.app _ (pt a) = pt (ψ a) := by
  have h : (fibreIso (L := L') 1).inv.app _ (pt a) =
      ComposableArrows.mk₀ (⟨fun _ => a⟩ : Fibre L' 1) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (fibreIso (L := L') 1).hom_inv_id (op ⦋0⦌))
      (ComposableArrows.mk₀ (⟨fun _ => a⟩ : Fibre L' 1)) |> fun e => by
        refine Eq.trans ?_ e
        exact congrArg ((fibreIso (L := L') 1).inv.app (op ⦋0⦌)) (Subtype.ext rfl)
  change (fibreIso (L := L) 1).hom.app _ ((nerveMap (memberMap ψ)).app _
    ((fibreIso (L := L') 1).inv.app _ (pt a))) = _
  rw [h]
  exact Subtype.ext rfl

/-- The pair of two elements. -/
abbrev pair (a b : L) : JoinFam L := ⟨2, ![a, b]⟩

/-- The projection of a pair to its first member. -/
def fstHom (a b : L) : pair a b ⟶ point a :=
  ⟨FinPtd.rho.{w} 2 0, fun i _ h => by
    fin_cases i
    · exact le_rfl
    · cases h⟩

/-- The projection of a pair to its second member. -/
def sndHom (a b : L) : pair a b ⟶ point b :=
  ⟨FinPtd.rho.{w} 2 1, fun i _ h => by
    fin_cases i
    · cases h
    · exact le_rfl⟩

/-- The join of a pair. -/
def joinHom (a b : L) : pair a b ⟶ point (a ⊔ b) :=
  ⟨FinPtd.fold.{w} 2, fun i _ _ => by
    fin_cases i
    · exact le_sup_left
    · exact le_sup_right⟩

/-- The three edges of a pair exhibit the join as the tensor product. -/
theorem isTensorTriple_pair (a b : L) :
    (joinCat L).IsTensorTriple (nerve.edgeMk (fstHom a b)) (nerve.edgeMk (sndHom a b))
      (nerve.edgeMk (joinHom a b)) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · exact nerveMap_app_mk₁ (index L) (fstHom a b)
  · exact isCoCartesianEdge_of_le_sup _ fun i =>
      le_push (fstHom a b).1 (pair a b).mem (a := 0) (by fin_cases i <;> rfl)
  · exact nerveMap_app_mk₁ (index L) (sndHom a b)
  · exact isCoCartesianEdge_of_le_sup _ fun i =>
      le_push (sndHom a b).1 (pair a b).mem (a := 1) (by fin_cases i <;> rfl)
  · exact nerveMap_app_mk₁ (index L) (joinHom a b)
  · exact isCoCartesianEdge_of_le_sup _ fun i => sup_le
      (le_push (joinHom a b).1 (pair a b).mem (a := 0) (by fin_cases i <;> rfl))
      (le_push (joinHom a b).1 (pair a b).mem (a := 1) (by fin_cases i <;> rfl))

/-- The only tensor product of two elements is their join. -/
theorem eq_sup_of_isTensorTriple {x : (nerve (JoinFam L)) _⦋0⦌} {a b c : L}
    {r₀ : Edge x (pt a).1} {r₁ : Edge x (pt b).1} {t : Edge x (pt c).1}
    (h : (joinCat L).IsTensorTriple r₀ r₁ t) : c = a ⊔ b := by
  obtain ⟨X, rfl⟩ := ComposableArrows.mk₀_surjective x
  obtain ⟨f₀, rfl⟩ := nerve.edgeMk_surjective r₀
  obtain ⟨f₁, rfl⟩ := nerve.edgeMk_surjective r₁
  obtain ⟨g, rfl⟩ := nerve.edgeMk_surjective t
  obtain ⟨⟨p₀, c₀⟩, ⟨p₁, c₁⟩, ⟨p, cg⟩⟩ := h
  have hcard : X.card = 2 := by
    have := congrArg (fun s : ComposableArrows FinPtd.{w} 1 => (s.obj 0).down) p
    exact this
  obtain ⟨n, m⟩ := X
  change n = 2 at hcard
  subst hcard
  have val : ∀ {k : L} (φ : (⟨2, m⟩ : JoinFam L) ⟶ point k) (ρ : FinPtd.of.{w} 2 ⟶ FinPtd.of 1),
      (nerveMap (index L)).app (op ⦋1⦌) (ComposableArrows.mk₁ φ) = ComposableArrows.mk₁ ρ →
        φ.1 = ρ := by
    intro k φ ρ e
    have e' : ComposableArrows.mk₁ ((index L).map φ) = ComposableArrows.mk₁ ρ :=
      (nerveMap_app_mk₁ (index L) φ).symm.trans e
    obtain ⟨h₁, h₂, h⟩ := (mk₁_eq_mk₁_iff _ _).1 e'
    have e1 : eqToHom h₁ = 𝟙 _ := rfl
    have e2 : eqToHom h₂.symm = 𝟙 _ := rfl
    rw [e1, e2] at h
    exact h.trans ((Category.id_comp _).trans (Category.comp_id _))
  have q₀ := val f₀ _ p₀
  have q₁ := val f₁ _ p₁
  have q := val g _ p
  have ha : a = m 0 := le_antisymm
    ((le_push_of_isCoCartesianEdge f₀ c₀ (0 : Fin 1)).trans (push_le _ _ fun i hi => by
      rw [q₀] at hi
      fin_cases i
      · exact le_rfl
      · cases hi))
    (f₀.2 (0 : Fin 2) (0 : Fin 1) (by rw [q₀]; rfl))
  have hb : b = m 1 := le_antisymm
    ((le_push_of_isCoCartesianEdge f₁ c₁ (0 : Fin 1)).trans (push_le _ _ fun i hi => by
      rw [q₁] at hi
      fin_cases i
      · cases hi
      · exact le_rfl))
    (f₁.2 (1 : Fin 2) (0 : Fin 1) (by rw [q₁]; rfl))
  rw [ha, hb]
  refine le_antisymm ((le_push_of_isCoCartesianEdge g cg (0 : Fin 1)).trans (push_le _ _ fun i _ => ?_))
    (sup_le (g.2 (0 : Fin 2) (0 : Fin 1) (by rw [q]; rfl)) (g.2 (1 : Fin 2) (0 : Fin 1) (by rw [q]; rfl)))
  fin_cases i
  · exact le_sup_left
  · exact le_sup_right

/-- Edges with the morphisms `f`, `g` and `k` compose as soon as the pointed maps do. -/
theorem nonempty_compStruct_of_eq {X Y Z : JoinFam L} (f : X ⟶ Y) (g : Y ⟶ Z) (k : X ⟶ Z)
    {x y z : (nerve (JoinFam L)) _⦋0⦌} {a : Edge x y} {b : Edge y z} {c : Edge x z}
    (ha : a.edge = ComposableArrows.mk₁ f) (hb : b.edge = ComposableArrows.mk₁ g)
    (hc : c.edge = ComposableArrows.mk₁ k) (h : (f ≫ g).1 = k.1) :
    Nonempty (Edge.CompStruct a b c) := by
  obtain rfl : x = ComposableArrows.mk₀ X :=
    a.src_eq.symm.trans ((congrArg _ ha).trans (δ_one_mk₁ f))
  obtain rfl : y = ComposableArrows.mk₀ Y :=
    a.tgt_eq.symm.trans ((congrArg _ ha).trans (δ_zero_mk₁ f))
  obtain rfl : z = ComposableArrows.mk₀ Z :=
    b.tgt_eq.symm.trans ((congrArg _ hb).trans (δ_zero_mk₁ g))
  obtain rfl : a = nerve.edgeMk f := Edge.ext ha
  obtain rfl : b = nerve.edgeMk g := Edge.ext hb
  obtain rfl : c = nerve.edgeMk k := Edge.ext hc
  exact (nerve.nonempty_compStruct_iff f g k).2 (Subtype.ext h)

variable {φ : L →o L'} {ψ : L' →o L} (gc : GaloisConnection φ ψ) (h0 : φ ⊥ = ⊥)
  (h2 : ∀ x y, φ (x ⊔ y) = φ x ⊔ φ y)
  (adj : Adjunction (underlyingFunctor (isSymmetricMonoidalFunctor_mapMonotone φ h0 h2))
    (upperMap ψ))

/-- The component of the counit at an element is the inequality `φ (ψ a) ≤ a`. -/
theorem exists_counit_eq (a : L') :
    ∃ h : φ (ψ a) ≤ a, ((TwoCells.componentEdge
        (f := upperMap ψ ≫ underlyingFunctor (isSymmetricMonoidalFunctor_mapMonotone φ h0 h2))
        (g := 𝟙 _) adj.counit adj.ι₀_counit adj.ι₁_counit (pt a)).map
          (underlying (proj L')).ι).edge = ComposableArrows.mk₁ (pointHom h) := by
  have hsrc : (upperMap ψ ≫
      underlyingFunctor (isSymmetricMonoidalFunctor_mapMonotone φ h0 h2)).hom.app _ (pt a) =
        pt (φ (ψ a)) :=
    (congrArg ((underlyingFunctor (isSymmetricMonoidalFunctor_mapMonotone φ h0 h2)).hom.app _)
      (upperMap_pt ψ a)).trans (Subtype.ext (nerveMap_app_mk₀ (mapMonotone φ) (point (ψ a))))
  let E := TwoCells.componentEdge
    (f := upperMap ψ ≫ underlyingFunctor (isSymmetricMonoidalFunctor_mapMonotone φ h0 h2))
    (g := 𝟙 _) adj.counit adj.ι₀_counit adj.ι₁_counit (pt a)
  obtain ⟨h, he⟩ := exists_map_ι_eq (L := L') (a := φ (ψ a)) (b := a)
    (Edge.mk E.edge (E.src_eq.trans hsrc) E.tgt_eq)
  exact ⟨h, congrArg Edge.edge he⟩

/-- The two ends of a projection map do not depend on the choices: they are the two joins. -/
theorem eq_of_isProjectionMap {M : L'} {N : L} {P : (underlyingQCat (joinCat L)).obj _⦋0⦌}
    {Q : (underlyingQCat (joinCat L')).obj _⦋0⦌} {d : Edge P ((upperMap ψ).hom.app _ Q)}
    (hd : IsProjectionMap (isSymmetricMonoidalFunctor_mapMonotone φ h0 h2) adj (pt M) (pt N) d) :
    P = pt (ψ M ⊔ N) ∧ Q = pt (M ⊔ φ N) := by
  obtain ⟨x, r₀, r₁, t, y, s₀, s₁, t', -, -, -, -, hC, hD, -⟩ := hd
  obtain ⟨p, rfl⟩ := exists_eq_pt P
  obtain ⟨q, rfl⟩ := exists_eq_pt Q
  have hN : (nerveMap (mapMonotone φ)).app _ (pt N).1 = (pt (φ N)).1 :=
    nerveMap_app_mk₀ (mapMonotone φ) (point N)
  exact ⟨congrArg pt (eq_sup_of_isTensorTriple (L := L) (a := ψ M)
      (r₀ := Edge.mk r₀.edge r₀.src_eq (r₀.tgt_eq.trans (congrArg Subtype.val (upperMap_pt ψ M))))
      (r₁ := r₁) (t := t) hC),
    congrArg pt (eq_sup_of_isTensorTriple (L := L') (r₀ := s₀)
      (r₁ := Edge.mk s₁.edge s₁.src_eq (s₁.tgt_eq.trans hN)) (t := t') hD)⟩

include gc in
/-- The inequality `ψ M ⊔ N ≤ ψ (M ⊔ φ N)` is a projection map. -/
theorem exists_isProjectionMap (M : L') (N : L) :
    ∃ d : Edge (pt (ψ M ⊔ N)) ((upperMap ψ).hom.app _ (pt (M ⊔ φ N))),
      IsProjectionMap (isSymmetricMonoidalFunctor_mapMonotone φ h0 h2) adj (pt M) (pt N) d := by
  have hle : ψ M ⊔ N ≤ ψ (M ⊔ φ N) :=
    sup_le (ψ.monotone le_sup_left) ((gc _ _).1 le_sup_right)
  obtain ⟨d, hd⟩ : ∃ d : Edge (pt (ψ M ⊔ N)) ((upperMap ψ).hom.app _ (pt (M ⊔ φ N))),
      d.edge = (ptEdge hle).edge :=
    ⟨Edge.mk (ptEdge hle).edge (ptEdge hle).src_eq
      ((ptEdge hle).tgt_eq.trans (upperMap_pt ψ _).symm), rfl⟩
  refine ⟨d, ?_⟩
  have hv : ∀ i j, (some i : Option (Fin 2)) = some j →
      (fun a => φ (![ψ M, N] a)) i ≤ ![M, φ N] j := by
    intro i j h
    obtain rfl := Option.some_injective _ h
    fin_cases i
    · exact gc.l_u_le M
    · exact le_rfl
  let v : (mapMonotone φ).obj (pair (ψ M) N) ⟶ pair M (φ N) := ⟨some, hv⟩
  let e : (mapMonotone φ).obj (point (ψ M ⊔ N)) ⟶ point (M ⊔ φ N) :=
    ⟨some, fun _ _ _ => (h2 _ _).le.trans (sup_le_sup (gc.l_u_le M) le_rfl)⟩
  refine ⟨ComposableArrows.mk₀ (pair (ψ M) N),
    Edge.mk (nerve.edgeMk (fstHom (ψ M) N)).edge (nerve.edgeMk (fstHom (ψ M) N)).src_eq
      ((nerve.edgeMk (fstHom (ψ M) N)).tgt_eq.trans (congrArg Subtype.val (upperMap_pt ψ M).symm)),
    nerve.edgeMk (sndHom (ψ M) N), nerve.edgeMk (joinHom (ψ M) N),
    ComposableArrows.mk₀ (pair M (φ N)), nerve.edgeMk (fstHom M (φ N)),
    Edge.mk (nerve.edgeMk (sndHom M (φ N))).edge (nerve.edgeMk (sndHom M (φ N))).src_eq
      ((nerve.edgeMk (sndHom M (φ N))).tgt_eq.trans
        (nerveMap_app_mk₀ (mapMonotone φ) (point N)).symm),
    nerve.edgeMk (joinHom M (φ N)),
    Edge.mk (nerve.edgeMk v).edge
      ((nerve.edgeMk v).src_eq.trans (nerveMap_app_mk₀ (mapMonotone φ) _).symm)
      (nerve.edgeMk v).tgt_eq,
    Edge.mk (nerve.edgeMk (v ≫ fstHom M (φ N))).edge
      ((nerve.edgeMk _).src_eq.trans (nerveMap_app_mk₀ (mapMonotone φ) _).symm)
      (nerve.edgeMk (v ≫ fstHom M (φ N))).tgt_eq,
    Edge.mk (nerve.edgeMk e).edge
      ((nerve.edgeMk e).src_eq.trans (nerveMap_app_mk₀ (mapMonotone φ) _).symm)
      (nerve.edgeMk e).tgt_eq,
    Edge.mk (nerve.edgeMk (v ≫ joinHom M (φ N))).edge
      ((nerve.edgeMk _).src_eq.trans (nerveMap_app_mk₀ (mapMonotone φ) _).symm)
      (nerve.edgeMk (v ≫ joinHom M (φ N))).tgt_eq,
    isTensorTriple_pair (ψ M) N, isTensorTriple_pair M (φ N), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (nerveMap_app_mk₁ (index L') v).trans
      (congrArg (fun s => s.edge) (nerve.edgeMk_id (FinPtd.of.{w} 2)))
  · obtain ⟨h, hε⟩ := exists_counit_eq h0 h2 adj M
    exact nonempty_compStruct_of_eq ((mapMonotone φ).map (fstHom (ψ M) N)) (pointHom h)
      (v ≫ fstHom M (φ N)) (nerveMap_app_mk₁ (mapMonotone φ) (fstHom (ψ M) N)) hε rfl
      (funext fun i => by fin_cases i <;> rfl)
  · exact nonempty_compStruct_of_eq v (fstHom M (φ N)) (v ≫ fstHom M (φ N)) rfl rfl rfl rfl
  · exact nonempty_compStruct_of_eq v (sndHom M (φ N)) ((mapMonotone φ).map (sndHom (ψ M) N))
      rfl rfl (nerveMap_app_mk₁ (mapMonotone φ) (sndHom (ψ M) N))
      (funext fun i => by fin_cases i <;> rfl)
  · obtain ⟨h, hε⟩ := exists_counit_eq h0 h2 adj (M ⊔ φ N)
    have hd' : (((d.map (underlying (joinCat L).proj).ι).map (nerveMap (mapMonotone φ)))).edge =
        ComposableArrows.mk₁ ((mapMonotone φ).map (pointHom hle)) :=
      (congrArg ((nerveMap (mapMonotone φ)).app (op ⦋1⦌)) (congrArg Subtype.val hd)).trans
        (nerveMap_app_mk₁ (mapMonotone φ) (pointHom hle))
    exact nonempty_compStruct_of_eq ((mapMonotone φ).map (pointHom hle)) (pointHom h) e
      hd' hε rfl (funext fun i => rfl)
  · exact nonempty_compStruct_of_eq ((mapMonotone φ).map (joinHom (ψ M) N)) e
      (v ≫ joinHom M (φ N)) (nerveMap_app_mk₁ (mapMonotone φ) (joinHom (ψ M) N)) rfl rfl
      (funext fun i => by fin_cases i <;> rfl)
  · exact nonempty_compStruct_of_eq v (joinHom M (φ N)) (v ≫ joinHom M (φ N)) rfl rfl rfl rfl

/-- An edge between elements is invertible exactly when they are equal. -/
theorem isInvertibleEdge_iff {a b : L} {z z' : (underlyingQCat (joinCat L)).obj _⦋0⦌}
    (hz : z = pt a) (hz' : z' = pt b) (d : Edge z z') : IsInvertibleEdge d ↔ a = b := by
  subst hz hz'
  constructor
  · rintro ⟨g, -, -, -⟩
    exact le_antisymm (exists_map_ι_eq d).choose (exists_map_ι_eq g).choose
  · rintro rfl
    obtain ⟨h, hd⟩ := exists_map_ι_eq d
    obtain rfl : d = Edge.id (pt a) := Edge.ext (Subtype.ext
      ((congrArg Edge.edge hd).trans ((congrArg (fun f => (nerve.edgeMk f).edge)
        (Subtype.ext (funext fun _ => rfl) : pointHom h = 𝟙 (point a))).trans
          (congrArg Edge.edge (nerve.edgeMk_id (point a))))))
    exact ⟨Edge.id _, Edge.id _, ⟨Edge.CompStruct.idComp _⟩, ⟨Edge.CompStruct.idComp _⟩⟩

/-- A projection map is invertible exactly when the two joins agree. -/
theorem isInvertibleEdge_projectionMap_iff {M : L'} {N : L}
    {P : (underlyingQCat (joinCat L)).obj _⦋0⦌} {Q : (underlyingQCat (joinCat L')).obj _⦋0⦌}
    {d : Edge P ((upperMap ψ).hom.app _ Q)}
    (hd : IsProjectionMap (isSymmetricMonoidalFunctor_mapMonotone φ h0 h2) adj (pt M) (pt N) d) :
    IsInvertibleEdge d ↔ ψ M ⊔ N = ψ (M ⊔ φ N) := by
  obtain ⟨hP, hQ⟩ := eq_of_isProjectionMap h0 h2 adj hd
  exact isInvertibleEdge_iff hP ((congrArg ((upperMap ψ).hom.app _) hQ).trans (upperMap_pt ψ _)) d

/-- The identity map. -/
abbrev idHom : Bool →o Bool := OrderHom.id

/-- For the identity every projection map is invertible. -/
theorem isInvertibleEdge_projectionMap_id
    (adj : Adjunction
      (underlyingFunctor (isSymmetricMonoidalFunctor_mapMonotone idHom rfl fun _ _ => rfl))
      (upperMap idHom)) {M N : Bool} {P Q : (underlyingQCat (joinCat Bool)).obj _⦋0⦌}
    {d : Edge P ((upperMap idHom).hom.app _ Q)}
    (hd : IsProjectionMap (isSymmetricMonoidalFunctor_mapMonotone idHom rfl fun _ _ => rfl) adj
      (pt M) (pt N) d) : IsInvertibleEdge d :=
  (isInvertibleEdge_projectionMap_iff (φ := idHom) (ψ := idHom) rfl (fun _ _ => rfl) adj hd).2 rfl

/-- For the identity of `{0 < 1}` the projection formula holds. -/
theorem exists_satisfiesProjectionFormula_id :
    ∃ adj : Adjunction
      (underlyingFunctor (isSymmetricMonoidalFunctor_mapMonotone idHom rfl fun _ _ => rfl))
      (upperMap idHom), SatisfiesProjectionFormula
        (isSymmetricMonoidalFunctor_mapMonotone idHom rfl fun _ _ => rfl) adj := by
  have gc : GaloisConnection idHom idHom := fun _ _ => Iff.rfl
  obtain ⟨adj⟩ := nonempty_adjunction gc rfl fun _ _ => rfl
  refine ⟨adj, fun M N => ?_⟩
  obtain ⟨a, rfl⟩ := exists_eq_pt M
  obtain ⟨b, rfl⟩ := exists_eq_pt N
  exact ⟨⟨_, _, exists_isProjectionMap gc rfl (fun _ _ => rfl) adj a b⟩,
    fun _ _ _ hd => isInvertibleEdge_projectionMap_id adj hd⟩

/-- Some right adjoint of the identity of `{0 < 1}` satisfies the projection formula. -/
theorem exists_adjoint_satisfiesProjectionFormula :
    ∃ (G : underlyingQCat (joinCat Bool) ⟶ underlyingQCat (joinCat Bool))
      (adj : Adjunction
        (underlyingFunctor (isSymmetricMonoidalFunctor_mapMonotone idHom rfl fun _ _ => rfl)) G),
      SatisfiesProjectionFormula
        (isSymmetricMonoidalFunctor_mapMonotone idHom rfl fun _ _ => rfl) adj :=
  ⟨_, exists_satisfiesProjectionFormula_id⟩

/-- The join of a pair of truth values. -/
def orHom : Bool × Bool →o Bool where
  toFun x := x.1 || x.2
  monotone' := by decide

/-- The diagonal, the upper adjoint of the join. -/
def diagHom : Bool →o Bool × Bool where
  toFun x := (x, x)
  monotone' := by decide

/-- The join is lower adjoint to the diagonal. -/
theorem galoisConnection_orHom : GaloisConnection orHom diagHom := by
  unfold GaloisConnection
  decide

/-- The join of a pair of truth values preserves joins. -/
theorem orHom_sup : ∀ x y, orHom (x ⊔ y) = orHom x ⊔ orHom y := by decide

/-- For the join `{0 < 1}² → {0 < 1}` there is an adjunction whose projection map at `0` and
`(1, 0)` exists and is not invertible. -/
theorem exists_not_isInvertibleEdge_projectionMap :
    ∃ (adj : Adjunction (underlyingFunctor
        (isSymmetricMonoidalFunctor_mapMonotone orHom rfl orHom_sup)) (upperMap diagHom))
      (P : (underlyingQCat (joinCat (Bool × Bool))).obj _⦋0⦌)
      (Q : (underlyingQCat (joinCat Bool)).obj _⦋0⦌)
      (d : Edge P ((upperMap diagHom).hom.app _ Q)),
      IsProjectionMap (isSymmetricMonoidalFunctor_mapMonotone orHom rfl orHom_sup) adj
        (pt false) (pt (true, false)) d ∧ ¬ IsInvertibleEdge d := by
  obtain ⟨adj⟩ := nonempty_adjunction galoisConnection_orHom rfl orHom_sup
  obtain ⟨d, hd⟩ :=
    exists_isProjectionMap galoisConnection_orHom rfl orHom_sup adj false (true, false)
  refine ⟨adj, _, _, d, hd, fun h => ?_⟩
  exact absurd ((isInvertibleEdge_projectionMap_iff rfl orHom_sup adj hd).1 h) (by decide)

/-- For the join `{0 < 1}² → {0 < 1}` the projection formula fails. -/
theorem exists_not_satisfiesProjectionFormula :
    ∃ adj : Adjunction (underlyingFunctor
        (isSymmetricMonoidalFunctor_mapMonotone orHom rfl orHom_sup)) (upperMap diagHom),
      ¬ SatisfiesProjectionFormula
        (isSymmetricMonoidalFunctor_mapMonotone orHom rfl orHom_sup) adj := by
  obtain ⟨adj, P, Q, d, hd, hnd⟩ := exists_not_isInvertibleEdge_projectionMap
  exact ⟨adj, fun h => hnd ((h (pt false) (pt (true, false))).2 P Q d hd)⟩

/-! ### Sets with disjoint union -/

/-- Sets with disjoint union. -/
noncomputable abbrev setCat : SymmetricMonoidalInfinityCategory.{1} :=
  ⟨nerve TypeFam, TypeFam.proj, TypeFam.isSymmetricMonoidal_proj⟩

/-- The identity is a symmetric monoidal functor of sets. -/
theorem isSymmetricMonoidalFunctor_setId :
    IsSymmetricMonoidalFunctor setCat setCat (𝟙 setCat.total) :=
  ⟨Category.id_comp _, fun _ he => he⟩

/-- The identity functor of sets is its own right adjoint, with constant unit and counit. -/
noncomputable def setIdAdjunction :
    Adjunction (underlyingFunctor isSymmetricMonoidalFunctor_setId) (𝟙 (underlyingQCat setCat)) :=
  Adjunction.ofIso _ _
    ((Category.comp_id _).trans
      ((cancel_mono (underlying setCat.proj).ι).1 (by simp [underlyingMap])))
    ((Category.id_comp _).trans
      ((cancel_mono (underlying setCat.proj).ι).1 (by simp [underlyingMap])))

/-- The partial map of a morphism that is coCartesian in the sense of ordinary category theory
is a bijection onto the disjoint union of its target. -/
theorem existsUnique_of_isCoCartesianEdge {X Y : TypeFam} (f : X ⟶ Y)
    (h : IsCoCartesianEdge TypeFam.proj (ComposableArrows.mk₁ f)) (y : Y.total) :
    ∃! x, f.1.2 x = some y := by
  have hf := (isCoCartesianEdge_nerveMap_mk₁_iff TypeFam.index f).1 h
  let p := TypeFam.toPush f.1.1 X.mem
  have hp := TypeFam.existsUnique_of_bijective p (TypeFam.existsUnique_toPushFun _ _)
  obtain ⟨k, ⟨hk, hpk⟩, -⟩ := hp f (𝟙 (TypeFam.index.obj Y)) (Category.comp_id _)
  obtain ⟨l, ⟨hl, hfl⟩, -⟩ := hf p (𝟙 (TypeFam.index.obj Y)) (Category.comp_id _)
  have kl : k ≫ l = 𝟙 _ := (hp p (𝟙 _) (Category.comp_id _)).unique
    ⟨(Functor.map_comp _ k l).trans (by rw [hk, hl]; exact Category.comp_id _),
      by rw [← Category.assoc, hpk, hfl]⟩ ⟨TypeFam.index.map_id _, Category.comp_id _⟩
  have lk : l ≫ k = 𝟙 _ := (hf f (𝟙 _) (Category.comp_id _)).unique
    ⟨(Functor.map_comp _ l k).trans (by rw [hk, hl]; exact Category.comp_id _),
      by rw [← Category.assoc, hfl, hpk]⟩ ⟨TypeFam.index.map_id _, Category.comp_id _⟩
  have hy : (l.1.2 y).bind k.1.2 = some y :=
    congrFun (congrArg (fun g : Y ⟶ Y => g.1.2) lk) y
  obtain ⟨z, hz, hzy⟩ := Option.bind_eq_some_iff.1 hy
  obtain ⟨x, hx, hx'⟩ := TypeFam.existsUnique_toPushFun f.1.1 X.mem z
  refine ⟨x, ?_, fun x' (hx'' : f.1.2 x' = some y) => hx' x' ?_⟩
  · exact ((congrFun (congrArg (fun g : X ⟶ Y => g.1.2) hpk) x).symm.trans
      (congrArg (Option.bind · k.1.2) hx)).trans hzy
  · replace hx'' : (p.1.2 x').bind k.1.2 = some y :=
      (congrFun (congrArg (fun g : X ⟶ Y => g.1.2) hpk) x').trans hx''
    obtain ⟨z', hz', hz'y⟩ := Option.bind_eq_some_iff.1 hx''
    have h' : (k.1.2 z').bind l.1.2 = some z' :=
      congrFun (congrArg (fun g : TypeFam.push f.1.1 X.mem ⟶ TypeFam.push f.1.1 X.mem => g.1.2) kl) z'
    rw [hz'y] at h'
    obtain rfl : z = z' := Option.some.inj (hz.symm.trans h')
    exact hz'

/-- The edge of a morphism that composes with another to a third, at the level of morphisms. -/
theorem comp_eq_of_compStruct {X Y Z : TypeFam} {f : X ⟶ Y} {g : Y ⟶ Z} {k : X ⟶ Z}
    {x y z : (nerve TypeFam) _⦋0⦌} {a : Edge x y} {b : Edge y z} {c : Edge x z}
    (ha : a.edge = ComposableArrows.mk₁ f) (hb : b.edge = ComposableArrows.mk₁ g)
    (hc : c.edge = ComposableArrows.mk₁ k) (h : Nonempty (Edge.CompStruct a b c)) : f ≫ g = k := by
  obtain rfl : x = ComposableArrows.mk₀ X :=
    a.src_eq.symm.trans ((congrArg _ ha).trans (ComposableArrows.ext₀ rfl))
  obtain rfl : y = ComposableArrows.mk₀ Y :=
    a.tgt_eq.symm.trans ((congrArg _ ha).trans (ComposableArrows.ext₀ rfl))
  obtain rfl : z = ComposableArrows.mk₀ Z :=
    b.tgt_eq.symm.trans ((congrArg _ hb).trans (ComposableArrows.ext₀ rfl))
  obtain rfl : a = nerve.edgeMk f := Edge.ext ha
  obtain rfl : b = nerve.edgeMk g := Edge.ext hb
  obtain rfl : c = nerve.edgeMk k := Edge.ext hc
  exact (nerve.nonempty_compStruct_iff f g k).1 h

/-- Edges with the morphisms `f`, `g` and `k` compose if the morphisms do. -/
theorem nonempty_compStruct_of_hom {X Y Z : TypeFam} {f : X ⟶ Y} {g : Y ⟶ Z} {k : X ⟶ Z}
    {x y z : (nerve TypeFam) _⦋0⦌} {a : Edge x y} {b : Edge y z} {c : Edge x z}
    (ha : a.edge = ComposableArrows.mk₁ f) (hb : b.edge = ComposableArrows.mk₁ g)
    (hc : c.edge = ComposableArrows.mk₁ k) (h : f ≫ g = k) :
    Nonempty (Edge.CompStruct a b c) := by
  obtain rfl : x = ComposableArrows.mk₀ X :=
    a.src_eq.symm.trans ((congrArg _ ha).trans (ComposableArrows.ext₀ rfl))
  obtain rfl : y = ComposableArrows.mk₀ Y :=
    a.tgt_eq.symm.trans ((congrArg _ ha).trans (ComposableArrows.ext₀ rfl))
  obtain rfl : z = ComposableArrows.mk₀ Z :=
    b.tgt_eq.symm.trans ((congrArg _ hb).trans (ComposableArrows.ext₀ rfl))
  obtain rfl : a = nerve.edgeMk f := Edge.ext ha
  obtain rfl : b = nerve.edgeMk g := Edge.ext hb
  obtain rfl : c = nerve.edgeMk k := Edge.ext hc
  exact (nerve.nonempty_compStruct_iff f g k).2 h

/-- The counit of the identity adjunction of sets has identities as components. -/
theorem componentEdge_setId (T : Type) (z : (underlyingQCat setCat).obj _⦋0⦌)
    (hz : z.1 = ComposableArrows.mk₀ (TypeFam.single.obj T)) :
    ((TwoCells.componentEdge (f := 𝟙 _ ≫ underlyingFunctor isSymmetricMonoidalFunctor_setId)
      (g := 𝟙 _) setIdAdjunction.counit setIdAdjunction.ι₀_counit setIdAdjunction.ι₁_counit z).map
        (underlying setCat.proj).ι).edge = ComposableArrows.mk₁ (𝟙 (TypeFam.single.obj T)) := by
  have h : SSet.yonedaEquiv (lift (SSet.const z) (𝟙 Δ[1]) ≫
      fst (underlyingQCat setCat).obj Δ[1]) = ((underlyingQCat setCat).obj).σ 0 z :=
    component_fst_comp (𝟙 _) z
  refine (congrArg Subtype.val h).trans ?_
  change (nerve TypeFam).σ 0 z.1 = _
  rw [hz]
  exact (congrArg Edge.edge (nerve.edgeMk_id (TypeFam.single.obj T))).symm

/-- With sets under disjoint union the projection maps of the identity functor are
bijections: their composite with one disjoint union is a bijection followed by the other. -/
theorem bijective_projectionMap_setId {A B : Type}
    {M N P Q : (underlyingQCat setCat).obj _⦋0⦌} (d : Edge P Q)
    (hd : IsProjectionMap isSymmetricMonoidalFunctor_setId setIdAdjunction M N d) (φ : A ⟶ B)
    (hφ : d.edge.1 = ComposableArrows.mk₁ (TypeFam.single.map φ)) : Function.Bijective φ := by
  obtain ⟨x, r₀, r₁, t, y, s₀, s₁, t', v, c, e, m, ⟨⟨hr₀, kr₀⟩, ⟨hr₁, kr₁⟩, ⟨ht, kt⟩⟩,
    ⟨⟨hs₀, ks₀⟩, ⟨hs₁, ks₁⟩, ⟨ht', kt'⟩⟩, hv, hc, hvs₀, hvs₁, he, hm, hvm⟩ := hd
  obtain ⟨X, rfl⟩ := ComposableArrows.mk₀_surjective x
  obtain ⟨Y, rfl⟩ := ComposableArrows.mk₀_surjective y
  have single_of : ∀ (z : (underlyingQCat setCat).obj _⦋0⦌),
      ∃ T : Type, z.1 = ComposableArrows.mk₀ (TypeFam.single.obj T) := fun z => by
    obtain ⟨T, hT⟩ := TypeFam.exists_of_mem_fibre_zero z.1 z.2
    exact ⟨T 0, hT.trans (congrArg ComposableArrows.mk₀
      (congrArg (TypeFam.mk 1) (funext fun i => congrArg T (Subsingleton.elim i 0))))⟩
  obtain ⟨M, pM⟩ := M
  obtain ⟨N, pN⟩ := N
  obtain ⟨P, pP⟩ := P
  obtain ⟨Q, pQ⟩ := Q
  obtain ⟨TM, hM⟩ := single_of ⟨M, pM⟩
  obtain ⟨TN, hN⟩ := single_of ⟨N, pN⟩
  dsimp only at hM hN
  subst hM hN
  have hP : P = ComposableArrows.mk₀ (TypeFam.single.obj A) :=
    (congrArg Subtype.val d.src_eq).symm.trans
      ((congrArg ((nerve TypeFam).δ 1) hφ).trans (ComposableArrows.ext₀ rfl))
  have hQ : Q = ComposableArrows.mk₀ (TypeFam.single.obj B) :=
    (congrArg Subtype.val d.tgt_eq).symm.trans
      ((congrArg ((nerve TypeFam).δ 0) hφ).trans (ComposableArrows.ext₀ rfl))
  subst hP hQ
  obtain ⟨fr₀, rfl⟩ := nerve.edgeMk_surjective r₀
  obtain ⟨fr₁, rfl⟩ := nerve.edgeMk_surjective r₁
  obtain ⟨ft, rfl⟩ := nerve.edgeMk_surjective t
  obtain ⟨fs₀, rfl⟩ := nerve.edgeMk_surjective s₀
  obtain ⟨fs₁, rfl⟩ := nerve.edgeMk_surjective s₁
  obtain ⟨ft', rfl⟩ := nerve.edgeMk_surjective t'
  obtain ⟨fv, rfl⟩ := nerve.edgeMk_surjective v
  obtain ⟨fc, rfl⟩ := nerve.edgeMk_surjective c
  obtain ⟨fe, rfl⟩ := nerve.edgeMk_surjective e
  obtain ⟨fm, rfl⟩ := nerve.edgeMk_surjective m
  have h₁ := comp_eq_of_compStruct (f := fr₀) (g := 𝟙 _) (k := fc) rfl (componentEdge_setId TM _ rfl) rfl hc
  have h₂ := comp_eq_of_compStruct (f := fv) (g := fs₀) (k := fc) rfl rfl rfl hvs₀
  have h₃ := comp_eq_of_compStruct (f := fv) (g := fs₁) (k := fr₁) rfl rfl rfl hvs₁
  have h₄ : TypeFam.single.map φ ≫ 𝟙 _ = fe := by
    refine comp_eq_of_compStruct ?_ ?_ rfl he
    exacts [hφ, componentEdge_setId B _ rfl]
  have h₅ := comp_eq_of_compStruct (f := ft) (g := fe) (k := fm) rfl rfl rfl hm
  have h₆ := comp_eq_of_compStruct (f := fv) (g := ft') (k := fm) rfl rfl rfl hvm
  rw [Category.comp_id] at h₁ h₄
  subst h₁ h₄
  replace h₅ := h₅.trans h₆.symm
  clear h₆
  obtain ⟨n, X⟩ := X
  obtain ⟨n', Y⟩ := Y
  obtain rfl : n = 2 := congrArg (fun s : ComposableArrows FinPtd.{1} 1 => (s.obj 0).down) hr₀
  obtain rfl : n' = 2 := congrArg (fun s : ComposableArrows FinPtd.{1} 1 => (s.obj 0).down) hs₀
  have q : ∀ {W : TypeFam} {T : Type} (g : W ⟶ TypeFam.single.obj T) (α : TypeFam.index.obj W ⟶
      TypeFam.index.obj (TypeFam.single.obj T)),
      setCat.proj.app _ (nerve.edgeMk g).edge = ComposableArrows.mk₁ α → g.1.1 = α :=
    fun g α h => mk₁_injective ((nerveMap_app_mk₁ TypeFam.index g).symm.trans h)
  have qv : fv.1.1 = some :=
    mk₁_injective ((nerveMap_app_mk₁ TypeFam.index fv).symm.trans
      (hv.trans (congrArg Edge.edge (nerve.edgeMk_id (FinPtd.of.{1} 2))).symm))
  have member : ∀ (i : Fin 2) {T : Type} (g : (⟨2, Y⟩ : TypeFam) ⟶ TypeFam.single.obj T)
      (g' : (⟨2, X⟩ : TypeFam) ⟶ TypeFam.single.obj T),
      fv ≫ g = g' → g.1.1 = FinPtd.rho.{1} 2 i →
      IsCoCartesianEdge TypeFam.proj (ComposableArrows.mk₁ g) →
      IsCoCartesianEdge TypeFam.proj (ComposableArrows.mk₁ g') →
      ∀ b : Y i, ∃! x, fv.1.2 x = some ⟨i, b⟩ := by
    intro i T g g' hgg' hgi hg hg' b
    subst hgg'
    obtain ⟨z, hz⟩ : ∃ z, g.1.2 ⟨i, b⟩ = some z := Option.isSome_iff_exists.1 (by
      have := g.2 ⟨i, b⟩
      rw [hgi] at this
      cases h : g.1.2 ⟨i, b⟩ with
      | none => rw [h] at this; simp [FinPtd.rho] at this
      | some _ => rfl)
    obtain ⟨x, hx, hx'⟩ := existsUnique_of_isCoCartesianEdge _ hg' z
    obtain ⟨y, hy, hyz⟩ := Option.bind_eq_some_iff.1 hx
    obtain rfl := (existsUnique_of_isCoCartesianEdge g hg z).unique hyz hz
    refine ⟨x, hy, fun x' hx'' => hx' x' ?_⟩
    change (fv.1.2 x').bind g.1.2 = some z
    rw [hx'']
    exact hz
  have hall : ∀ y : (⟨2, Y⟩ : TypeFam).total, ∃! x, fv.1.2 x = some y := fun y => by
    obtain ⟨i, b⟩ := y
    change Fin 2 at i
    fin_cases i
    exacts [member 0 fs₀ fr₀ h₂ (q fs₀ _ hs₀) ks₀ kr₀ b,
      member 1 fs₁ fr₁ h₃ (q fs₁ _ hs₁) ks₁ kr₁ b]
  have htot : ∀ z, ∃! x, (fv ≫ ft').1.2 x = some z := fun z => by
    obtain ⟨y, hy, hy'⟩ := existsUnique_of_isCoCartesianEdge ft' kt' z
    obtain ⟨x, hx, hx'⟩ := hall y
    refine ⟨x, (congrArg (Option.bind · ft'.1.2) hx).trans hy, fun x' h' => ?_⟩
    obtain ⟨y', hy₁, hy₂⟩ := Option.bind_eq_some_iff.1 h'
    obtain rfl := hy' y' hy₂
    exact hx' x' hy₁
  rw [← h₅] at htot
  have ht₁ := existsUnique_of_isCoCartesianEdge ft kt
  constructor
  · intro a a' haa'
    obtain ⟨x, hx, -⟩ := ht₁ ⟨(0 : Fin 1), a⟩
    obtain ⟨x', hx', -⟩ := ht₁ ⟨(0 : Fin 1), a'⟩
    obtain rfl : x = x' := (htot ⟨(0 : Fin 1), φ a⟩).unique
      ((congrArg (Option.bind · (TypeFam.single.map φ).1.2) hx).trans rfl)
      (((congrArg (Option.bind · (TypeFam.single.map φ).1.2) hx').trans rfl).trans (by rw [haa']; rfl))
    exact eq_of_heq (Sigma.mk.inj (Option.some.inj (hx.symm.trans hx'))).2
  · intro b
    obtain ⟨x, hx, -⟩ := htot ⟨(0 : Fin 1), b⟩
    obtain ⟨⟨_, a⟩, ha, ha'⟩ := Option.bind_eq_some_iff.1 hx
    exact ⟨a, eq_of_heq (Sigma.mk.inj (Option.some.inj ha')).2⟩

/-- The identity of `Bool ⊕ Bool` is a projection map of the identity functor of sets at `Bool`
and `Bool`. -/
theorem exists_isProjectionMap_setId :
    ∃ (M N P : (underlyingQCat setCat).obj _⦋0⦌) (d : Edge P P) (φ : (Σ _ : Fin 2, Bool) ⟶ (Σ _ : Fin 2, Bool)),
      IsProjectionMap isSymmetricMonoidalFunctor_setId setIdAdjunction M N d ∧
        d.edge.1 = ComposableArrows.mk₁ (TypeFam.single.map φ) := by
  have mem : ∀ T : Type, ComposableArrows.mk₀ (TypeFam.single.obj T) ∈
      (fibre TypeFam.proj (NFin.pt 1)).obj (op ⦋0⦌) :=
    fun T => TypeFam.range_nerveMap_single_le _
      ⟨ComposableArrows.mk₀ T, nerveMap_app_mk₀ TypeFam.single T⟩
  let b : Fin 2 → Type := fun _ => Bool
  let φ : (Σ _ : Fin 2, Bool) ⟶ (Σ _ : Fin 2, Bool) := 𝟙 _
  let p : (TypeFam.fam 2).obj b ⟶ TypeFam.single.obj ((Σ _ : Fin 2, Bool)) := TypeFam.foldHom b
  let k := TypeFam.single.map φ
  refine ⟨⟨_, mem Bool⟩, ⟨_, mem Bool⟩, ⟨_, mem ((Σ _ : Fin 2, Bool))⟩,
    Edge.mk ⟨ComposableArrows.mk₁ k, TypeFam.range_nerveMap_single_le _
      ⟨ComposableArrows.mk₁ φ, nerveMap_app_mk₁ TypeFam.single φ⟩⟩
      (Subtype.ext (ComposableArrows.ext₀ rfl)) (Subtype.ext (ComposableArrows.ext₀ rfl)),
    φ, ?_, rfl⟩
  have pr : ∀ i : Fin 2, setCat.IsTensorTriple (w := ComposableArrows.mk₀ (TypeFam.single.obj
      ((Σ _ : Fin 2, Bool)))) (nerve.edgeMk (TypeFam.evalHom 0 b)) (nerve.edgeMk (TypeFam.evalHom 1 b))
      (nerve.edgeMk p) := fun _ =>
    ⟨⟨nerveMap_app_mk₁ TypeFam.index _, TypeFam.isCoCartesianEdge_evalHom 0 b⟩,
      ⟨nerveMap_app_mk₁ TypeFam.index _, TypeFam.isCoCartesianEdge_evalHom 1 b⟩,
      ⟨nerveMap_app_mk₁ TypeFam.index _, TypeFam.isCoCartesianEdge_foldHom b⟩⟩
  refine ⟨_, nerve.edgeMk (TypeFam.evalHom 0 b), nerve.edgeMk (TypeFam.evalHom 1 b),
    nerve.edgeMk p, _, nerve.edgeMk (TypeFam.evalHom 0 b), nerve.edgeMk (TypeFam.evalHom 1 b),
    nerve.edgeMk p, nerve.edgeMk (𝟙 ((TypeFam.fam 2).obj b)),
    nerve.edgeMk (TypeFam.evalHom 0 b), nerve.edgeMk k, nerve.edgeMk (p ≫ k),
    pr 0, pr 0, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (nerveMap_app_mk₁ TypeFam.index _).trans
      (congrArg Edge.edge (nerve.edgeMk_id (FinPtd.of.{1} 2)))
  · exact nonempty_compStruct_of_hom rfl (componentEdge_setId _ _ rfl) rfl (Category.comp_id _)
  · exact (nerve.nonempty_compStruct_iff _ _ _).2 (Category.id_comp _)
  · exact (nerve.nonempty_compStruct_iff _ _ _).2 (Category.id_comp _)
  · exact nonempty_compStruct_of_hom rfl (componentEdge_setId _ _ rfl) rfl (Category.comp_id k)
  · exact (nerve.nonempty_compStruct_iff _ _ _).2 rfl
  · exact (nerve.nonempty_compStruct_iff _ _ _).2
      ((Category.id_comp p).trans (Category.comp_id p).symm |>.trans
        (congrArg (p ≫ ·) (TypeFam.single.map_id _).symm))

end InfinityCat.ProjectionMapSanity
