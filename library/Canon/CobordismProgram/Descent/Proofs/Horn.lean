import Canon.CobordismProgram.Descent.Proofs.Anodyne

/-!
# Fibres of sharp maps over horns

A strong deformation retract is an anodyne extension. A horn retracts, in two steps, onto its
central vertex, so the fibre of a sharp map over that vertex includes into the total space by a
weak homotopy equivalence. Along an edge this passes to the fibre over every vertex of the horn.

## Main results

* `CobordismProgram.Descent.IsSharp.isWeakEquivalence_toSource_horn`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits
  HomotopicalAlgebra
open scoped SSet.modelCategoryQuillen
open SSet (baseChange.complex baseChange.map)

namespace CobordismProgram.Descent

open HigherCat

variable {X A C : SSet.{u}}

/-- A strong deformation retract is an anodyne extension. -/
theorem anodyneExtensions_of_deformation (c : C ⟶ A) [Mono c] (r : A ⟶ C)
    (H : A ⊗ Δ[1] ⟶ A) (i j : Fin 2)
    (hi : lift (𝟙 A) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) ≫ H = r ≫ c)
    (hj : lift (𝟙 A) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm j)) ≫ H = 𝟙 A)
    (hH : c ▷ Δ[1] ≫ H = fst _ _ ≫ c) (hr : c ≫ r = 𝟙 C) :
    SSet.anodyneExtensions c := by
  intro E B p hp
  have : Fibration p := (HomotopicalAlgebra.fibration_iff p).2 hp
  refine ⟨fun {top bottom} sq ↦ ?_⟩
  obtain ⟨G, hG, hG', -⟩ := exists_lift_cylinder_of_mono c (p := p) (H ≫ bottom) (fst _ _ ≫ top) i
    (r ≫ top)
    (by rw [reassoc_of% hH, Category.assoc, sq.w])
    (by rw [reassoc_of% hi, Category.assoc, sq.w])
    (by rw [reassoc_of% hr, lift_fst_assoc, Category.id_comp])
  refine CommSq.HasLift.mk' ⟨lift (𝟙 A) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm j)) ≫ G, ?_,
    by rw [Category.assoc, hG, reassoc_of% hj]⟩
  have e : c ≫ lift (𝟙 A) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm j)) =
      lift (𝟙 C) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm j)) ≫ c ▷ Δ[1] := by
    ext : 1 <;> simp
  rw [reassoc_of% e, hG', lift_fst_assoc, Category.id_comp]

variable {n : ℕ}

/-- A monotone homotopy within a simplex deforms a subcomplex onto a smaller one. -/
theorem anodyneExtensions_homOfLE {N M : (Δ[n] : SSet.{u}).Subcomplex} (hNM : N ≤ M)
    {f g : Fin (n + 1) →o Fin (n + 1)} (hfg : f ≤ g) (i j : Fin 2)
    (hM : ∀ (l : SimplexCategoryᵒᵖ) (x y : (Δ[n] : SSet.{u}).obj l), x ∈ M.obj l →
      (∀ k, SSet.stdSimplex.asOrderHom y k = f (SSet.stdSimplex.asOrderHom x k) ∨
        SSet.stdSimplex.asOrderHom y k = g (SSet.stdSimplex.asOrderHom x k)) → y ∈ M.obj l)
    (hi : ∀ (l : SimplexCategoryᵒᵖ) (x y : (Δ[n] : SSet.{u}).obj l), x ∈ M.obj l →
      (∀ k, SSet.stdSimplex.asOrderHom y k =
        if i = 0 then f (SSet.stdSimplex.asOrderHom x k) else g (SSet.stdSimplex.asOrderHom x k)) →
      y ∈ N.obj l)
    (hj : ∀ (l : SimplexCategoryᵒᵖ) (x : (Δ[n] : SSet.{u}).obj l), x ∈ M.obj l →
      ∀ k, (if j = 0 then f (SSet.stdSimplex.asOrderHom x k)
        else g (SSet.stdSimplex.asOrderHom x k)) = SSet.stdSimplex.asOrderHom x k)
    (hN : ∀ (l : SimplexCategoryᵒᵖ) (x : (Δ[n] : SSet.{u}).obj l), x ∈ N.obj l →
      ∀ k, f (SSet.stdSimplex.asOrderHom x k) = SSet.stdSimplex.asOrderHom x k ∧
        g (SSet.stdSimplex.asOrderHom x k) = SSet.stdSimplex.asOrderHom x k) :
    SSet.anodyneExtensions (SSet.Subcomplex.homOfLE hNM) := by
  let H₀ : (M : SSet.{u}) ⊗ Δ[1] ⟶ M :=
    SSet.Subcomplex.lift (M.ι ▷ Δ[1] ≫ simplexHomotopy f g hfg) (by
      rintro l - ⟨⟨⟨x, hx⟩, t⟩, rfl⟩
      exact hM l x _ hx fun k ↦ ite_eq_or_eq (SSet.stdSimplex.asOrderHom t k = 0) _ _)
  have hend : ∀ (v : Fin 2) (l : SimplexCategoryᵒᵖ) (x : (M : SSet.{u}).obj l) k,
      SSet.stdSimplex.asOrderHom ((lift (𝟙 (M : SSet.{u}))
        (SSet.const (SSet.stdSimplex.obj₀Equiv.symm v)) ≫ H₀).app l x).1 k =
      if v = 0 then f (SSet.stdSimplex.asOrderHom x.1 k)
        else g (SSet.stdSimplex.asOrderHom x.1 k) := fun _ _ _ _ ↦ rfl
  refine anodyneExtensions_of_deformation (SSet.Subcomplex.homOfLE hNM)
    (SSet.Subcomplex.lift (lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) ≫ H₀ ≫ M.ι)
      (by
        rintro l - ⟨x, rfl⟩
        exact hi l x.1 _ x.2 (hend i l x))) H₀ i j ?_ ?_ ?_ ?_
  · ext l x
    rfl
  · ext l x
    refine Subtype.ext (SSet.stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _
      (OrderHom.ext _ _ (funext fun k ↦ (hend j l x k).trans (hj l x.1 x.2 k)))))
  · ext l ⟨x, t⟩
    refine Subtype.ext (SSet.stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _
      (OrderHom.ext _ _ (funext fun k ↦ ?_))))
    change (if SSet.stdSimplex.asOrderHom t k = 0 then f (SSet.stdSimplex.asOrderHom x.1 k)
      else g (SSet.stdSimplex.asOrderHom x.1 k)) = SSet.stdSimplex.asOrderHom x.1 k
    rw [(hN l x.1 x.2 k).1, (hN l x.1 x.2 k).2, ite_self]
  · ext l x
    refine Subtype.ext (SSet.stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _
      (OrderHom.ext _ _ (funext fun k ↦ ?_))))
    refine (hend i l ((SSet.Subcomplex.homOfLE hNM).app l x) k).trans ?_
    change (if i = 0 then f (SSet.stdSimplex.asOrderHom x.1 k)
      else g (SSet.stdSimplex.asOrderHom x.1 k)) = SSet.stdSimplex.asOrderHom x.1 k
    rw [(hN l x.1 x.2 k).1, (hN l x.1 x.2 k).2, ite_self]

/-- The simplices of a simplex whose vertices are at least a given one. -/
def upperFace (i : Fin (n + 1)) : (Δ[n] : SSet.{u}).Subcomplex where
  obj _ := Set.ofPred fun x ↦ ∀ k, i ≤ SSet.stdSimplex.asOrderHom x k
  map f _ hx k := hx (f.unop.toOrderHom k)

/-- The constant simplices at a vertex. -/
def vertexFace (i : Fin (n + 1)) : (Δ[n] : SSet.{u}).Subcomplex where
  obj _ := Set.ofPred fun x ↦ ∀ k, SSet.stdSimplex.asOrderHom x k = i
  map f _ hx k := hx (f.unop.toOrderHom k)

/-- A subcomplex of a simplex that is a cone on a vertex is anodyne over the vertex. -/
theorem anodyneExtensions_homOfLE_vertexFace {L : (Δ[n] : SSet.{u}).Subcomplex} {i : Fin (n + 1)}
    (hL : ∀ (l : SimplexCategoryᵒᵖ) (x y : (Δ[n] : SSet.{u}).obj l), x ∈ L.obj l →
      (∀ k, SSet.stdSimplex.asOrderHom y k = SSet.stdSimplex.asOrderHom x k ∨
        SSet.stdSimplex.asOrderHom y k = i) → y ∈ L.obj l)
    (h : vertexFace i ≤ L) : SSet.anodyneExtensions (SSet.Subcomplex.homOfLE h) := by
  have h₁ : vertexFace i ≤ L ⊓ upperFace i :=
    le_inf h fun l x hx k ↦ (hx k).ge
  rw [show SSet.Subcomplex.homOfLE h =
    SSet.Subcomplex.homOfLE h₁ ≫ SSet.Subcomplex.homOfLE inf_le_left from rfl]
  refine SSet.anodyneExtensions.comp_mem _ _ ?_ ?_
  · refine anodyneExtensions_homOfLE h₁ (f := OrderHom.const _ i)
      (g := ⟨fun v ↦ max v i, fun a b hab ↦ max_le_max hab le_rfl⟩) (fun v ↦ le_max_right v i) 0 1
      (fun l x y hx hy ↦ ⟨hL l x y hx.1 fun k ↦ ?_, fun k ↦ ?_⟩)
      (fun l x y _ hy k ↦ (hy k).trans (if_pos rfl))
      (fun l x hx k ↦ (if_neg (by decide)).trans (max_eq_left (hx.2 k))) fun l x hx k ↦ ?_
    · rcases hy k with e | e
      · exact Or.inr e
      · exact Or.inl (e.trans (max_eq_left (hx.2 k)))
    · rcases hy k with e | e
      · exact e.ge
      · exact (le_max_right _ i).trans e.ge
    · exact ⟨(hx k).symm, max_eq_left (hx k).ge⟩
  · refine anodyneExtensions_homOfLE inf_le_left (f := OrderHom.id)
      (g := ⟨fun v ↦ max v i, fun a b hab ↦ max_le_max hab le_rfl⟩) (fun v ↦ le_max_left v i) 1 0
      (fun l x y hx hy ↦ hL l x y hx fun k ↦ ?_) (fun l x y hx hy ↦ ⟨hL l x y hx fun k ↦ ?_, ?_⟩)
      (fun l x _ k ↦ if_pos rfl) fun l x hx k ↦ ⟨rfl, max_eq_left (hx.2 k)⟩
    · rcases hy k with e | e
      · exact Or.inl e
      · rcases le_total (SSet.stdSimplex.asOrderHom x k) i with hle | hle
        · exact Or.inr (e.trans (max_eq_right hle))
        · exact Or.inl (e.trans (max_eq_left hle))
    · rw [hy k, if_neg (by decide)]
      rcases le_total (SSet.stdSimplex.asOrderHom x k) i with hle | hle
      · exact Or.inr (max_eq_right hle)
      · exact Or.inl (max_eq_left hle)
    · intro k
      rw [hy k, if_neg (by decide)]
      exact le_max_right _ _

/-- The fibre of a sharp map over any vertex of a horn includes into the source by a weak homotopy
equivalence. -/
theorem IsSharp.isWeakEquivalence_toSource_horn {i : Fin (n + 1)}
    {q : X ⟶ (Λ[n, i] : (Δ[n] : SSet.{u}).Subcomplex)} (hq : IsSharp q)
    (w : Δ[0] ⟶ (Λ[n, i] : (Δ[n] : SSet.{u}).Subcomplex)) :
    IsWeakEquivalence (toSource w q) := by
  let Λ : (Δ[n] : SSet.{u}).Subcomplex := Λ[n, i]
  obtain ⟨⟨x, hx⟩, rfl⟩ := SSet.yonedaEquiv.symm.surjective w
  obtain ⟨j, rfl⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective x
  have hj : ({j} : Set (Fin (n + 1))) ∪ {i} ≠ Set.univ := fun h ↦ hx (by
    rw [← h]
    exact congrArg (· ∪ {i}) (Set.range_const (ι := Fin 1) (c := j)))
  have hΛ : ∀ (l : SimplexCategoryᵒᵖ) (y : (Δ[n] : SSet.{u}).obj l),
      (∀ k, SSet.stdSimplex.asOrderHom y k ∈ ({j} ∪ {i} : Set (Fin (n + 1)))) → y ∈ Λ.obj l :=
    fun l y hy h ↦ hj (Set.eq_univ_iff_forall.2 fun k ↦ by
      rcases Set.eq_univ_iff_forall.1 h k with ⟨m, rfl⟩ | e
      · exact hy m
      · exact Or.inr e)
  -- the central vertex
  have h₀ : vertexFace i ≤ Λ := fun l y hy ↦ hΛ l y fun k ↦ Or.inr (hy k)
  have hc : SSet.anodyneExtensions (SSet.Subcomplex.homOfLE h₀) :=
    anodyneExtensions_homOfLE_vertexFace (L := Λ) (fun l y z hy hz ↦ show _ ≠ _ from fun h ↦
      (show Set.range (SSet.stdSimplex.asOrderHom y) ∪ {i} ≠ Set.univ from hy)
      (Set.eq_univ_iff_forall.2 fun k ↦ by
      rcases Set.eq_univ_iff_forall.1 h k with ⟨m, rfl⟩ | e
      · rcases hz m with e | e
        · exact Or.inl ⟨m, e.symm⟩
        · exact Or.inr e
      · exact Or.inr e)) h₀
  let v : Δ[0] ⟶ (vertexFace i : SSet.{u}) :=
    SSet.yonedaEquiv.symm ⟨SSet.stdSimplex.obj₀Equiv.symm i, fun _ ↦ rfl⟩
  have hv : ∀ l, Function.Bijective (v.app l) := fun l ↦ ⟨fun s s' _ ↦
    SSet.stdSimplex.objEquiv.injective (SimplexCategory.isTerminalZero.hom_ext _ _),
    fun ⟨y, hy⟩ ↦ ⟨SSet.stdSimplex.objEquiv.symm (SimplexCategory.isTerminalZero.from _),
      Subtype.ext (SSet.stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _
        (OrderHom.ext _ _ (funext fun k ↦ (hy k).symm))))⟩⟩
  have hcentre : IsWeakEquivalence (toSource (v ≫ SSet.Subcomplex.homOfLE h₀) q) := by
    have hb : ∀ l, Function.Bijective ((reindex v rfl q :
        (baseChange.complex (v ≫ SSet.Subcomplex.homOfLE h₀) q : SSet.{u}) ⟶ _).app l) := fun l ↦
      ⟨fun z z' e ↦ Subtype.ext (Prod.ext (congrArg (fun p ↦ p.1.1) e)
        ((hv l).1 (congrArg (fun p ↦ p.1.2) e))), fun ⟨⟨z, t⟩, hz⟩ ↦ by
        obtain ⟨s, rfl⟩ := (hv l).2 t
        exact ⟨⟨(z, s), hz⟩, rfl⟩⟩
    have hid : IsWeakEquivalence (toSource (𝟙 (Λ : SSet.{u})) q) :=
      have := (isPullback (𝟙 (Λ : SSet.{u})) q).isIso_fst_of_isIso
      isWeakEquivalence_of_isIso _
    exact show IsWeakEquivalence (reindex v rfl q ≫
        reindex (SSet.Subcomplex.homOfLE h₀) (Category.comp_id _) q ≫ toSource (𝟙 _) q) from
      (isWeakEquivalence_of_bijective _ hb).comp
        ((hq.isWeakEquivalence_reindex_of_anodyne _ (Category.comp_id _) hc).comp hid)
  -- an edge joining the two vertices
  let e₀ : (Δ[n] : SSet.{u}) _⦋1⦌ := SSet.stdSimplex.edge n (min i j) (max i j) min_le_max
  have he₀ : e₀ ∈ Λ.obj (op ⦋1⦌) := hΛ _ _ fun k ↦ by
    change ![min i j, max i j] k ∈ ({j} ∪ {i} : Set (Fin (n + 1)))
    fin_cases k <;> rcases le_total i j with hle | hle <;> simp [hle]
  let e : Δ[1] ⟶ (Λ : SSet.{u}) := SSet.yonedaEquiv.symm ⟨e₀, he₀⟩
  have hend : ∀ (m : Fin (n + 1)), m = i ∨ m = j → ∃ t : Δ[0] ⟶ (Δ[1] : SSet.{u}),
      ∀ hm : SSet.stdSimplex.obj₀Equiv.symm m ∈ Λ.obj (op ⦋0⦌),
        t ≫ e = SSet.yonedaEquiv.symm
          (⟨SSet.stdSimplex.obj₀Equiv.symm m, hm⟩ : (Λ : SSet.{u}).obj (op ⦋0⦌)) := by
    intro m hm
    have : ∃ k : Fin 2, ![min i j, max i j] k = m := by
      rcases le_total i j with hle | hle <;> rcases hm with rfl | rfl
      exacts [⟨0, min_eq_left hle⟩, ⟨1, max_eq_right hle⟩, ⟨1, max_eq_left hle⟩,
        ⟨0, min_eq_right hle⟩]
    obtain ⟨k, rfl⟩ := this
    refine ⟨SSet.yonedaEquiv.symm (SSet.stdSimplex.obj₀Equiv.symm k), fun _ ↦ ?_⟩
    ext l s
    refine Subtype.ext (SSet.stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _
      (OrderHom.ext _ _ (funext fun _ ↦ rfl))))
  obtain ⟨t, ht⟩ := hend i (Or.inl rfl)
  obtain ⟨t', ht'⟩ := hend j (Or.inr rfl)
  have hedge : IsWeakEquivalence (toSource e q) := by
    refine (hq e t).of_comp_left ?_
    have : IsWeakEquivalence (toSource (t ≫ e) q) := by
      rw [ht (h₀ _ fun _ ↦ rfl)]
      exact hcentre
    exact this
  rw [← ht' hx]
  exact show IsWeakEquivalence (reindex t' rfl q ≫ toSource e q) from (hq e t').comp hedge

end CobordismProgram.Descent
