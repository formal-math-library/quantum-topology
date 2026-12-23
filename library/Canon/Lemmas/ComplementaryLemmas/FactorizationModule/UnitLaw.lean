import Canon.Lemmas.ComplementaryLemmas.FactorizationModule.PlacedModule
import Canon.Lemmas.InfinityCat.AssociatedValue
import Canon.Lemmas.InfinityCat.ColimitInterchange
import Canon.Lemmas.InfinityCat.CommutativeModules.MembersUnique
import Canon.Lemmas.InfinityCat.NerveEdges

/-!
# The algebra is the unit of the tensor product of its modules

Let `A` be a commutative algebra whose modules form a symmetric monoidal infinity-category.  The
tensor product of `A` and a module `N` over `A` is `N`.

## Main results

* `ComplementaryLemmas.nonempty_iso_of_regular_member`
-/

universe u

open CategoryTheory SSet Simplicial Opposite InfinityCat

namespace ComplementaryLemmas

/-- An invertible map of `⟨1⟩` is the identity. -/
theorem isIso_eq_id (f : FinPtd.of.{u} 1 ⟶ FinPtd.of 1) [IsIso f] : f = 𝟙 _ := by
  funext i
  cases h : f i with
  | none =>
    have := congrFun (IsIso.hom_inv_id f) i
    change (f i).bind _ = some i at this
    rw [h] at this
    exact absurd this nofun
  | some j => exact congrArg some (Subsingleton.elim (α := Fin 1) j i)

/-- Composing an edge with an invertible edge of `⟨1⟩` does not change it. -/
theorem edge_eq_of_compStruct {a b c : NFin.{u} _⦋0⦌} (hb : b = NFin.pt 1) (hc : c = NFin.pt 1)
    {f : Edge a b} {g : Edge b c} {k : Edge a c} (hg : InfinityCat.IsInvertibleEdge g)
    (t : Nonempty (Edge.CompStruct f g k)) : k.edge = f.edge := by
  subst hb hc
  obtain ⟨a, rfl⟩ := nerveEquiv.symm.surjective a
  obtain ⟨f, rfl⟩ := nerve.edgeMk_surjective (y := FinPtd.of.{u} 1) f
  obtain ⟨g, rfl⟩ := nerve.edgeMk_surjective (x := FinPtd.of.{u} 1) (y := FinPtd.of.{u} 1) g
  obtain ⟨k, rfl⟩ := nerve.edgeMk_surjective (y := FinPtd.of.{u} 1) k
  have := isIso_of_isInvertibleEdge_edgeMk g hg
  have h := (nerve.nonempty_compStruct_iff f g k).1 t
  rw [isIso_eq_id g, Category.comp_id] at h
  rw [h]

variable {C : SSet.{u}} {q : C ⟶ NFin.{u}} [IsSymmetricMonoidal q]
  {A : (InfinityCat.operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}) _⦋0⦌}

/-- **The algebra is the unit of the tensor product of its modules**: if an object `W` over `⟨2⟩`
has a first member equivalent to `A`, then the product `M` of its members is equivalent to the
second member `N`. -/
theorem nonempty_iso_of_regular_member
    (h : IsCoCartesianFibration (commutativeModulesOver.proj q A))
    {W X N M : (commutativeModulesOver q A : SSet.{u}) _⦋0⦌}
    {e₀ : Edge W X} (h₀ : IsCoCartesianEdge (commutativeModulesOver.proj q A) e₀.edge)
    (hq₀ : (commutativeModulesOver.proj q A).app _ e₀.edge = (NFin.rho 2 0).edge)
    {e₁ : Edge W N} (h₁ : IsCoCartesianEdge (commutativeModulesOver.proj q A) e₁.edge)
    (hq₁ : (commutativeModulesOver.proj q A).app _ e₁.edge = (NFin.rho 2 1).edge)
    {e : Edge W M} (he : IsCoCartesianEdge (commutativeModulesOver.proj q A) e.edge)
    (hq : (commutativeModulesOver.proj q A).app _ e.edge = (NFin.fold 2).edge)
    {i : Edge X (regularModule q A).1} (hi : InfinityCat.IsInvertibleEdge i) :
    Nonempty (hoObj M ≅ hoObj N) := by
  have : InnerFibration q := IsSymmetricMonoidal.isCoCartesianFibration.1
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  have := h.1
  have : Quasicategory (commutativeModulesOver q A : SSet.{u}) :=
    quasicategory_of_innerFibration (commutativeModulesOver.proj q A)
  have hW : (commutativeModulesOver.proj q A).app _ W = NFin.pt 2 := by
    rw [← e₀.src_eq, δ_naturality_apply, hq₀, (NFin.rho 2 0).src_eq]
  have hX : (commutativeModulesOver.proj q A).app _ X = NFin.pt 1 := by
    rw [← e₀.tgt_eq, δ_naturality_apply, hq₀, (NFin.rho 2 0).tgt_eq]
  have hN : (commutativeModulesOver.proj q A).app _ N = NFin.pt 1 := by
    rw [← e₁.tgt_eq, δ_naturality_apply, hq₁, (NFin.rho 2 1).tgt_eq]
  have hM : (commutativeModulesOver.proj q A).app _ M = NFin.pt 1 := by
    rw [← e.tgt_eq, δ_naturality_apply, hq, (NFin.fold 2).tgt_eq]
  let W₁ : (commutativeModulesOver.fibreAt q A 2) _⦋0⦌ := ⟨W, (vertex_mem_fibre_iff _ _ _).2 hW⟩
  let N₁ : (commutativeModulesOver.fibreAt q A 1) _⦋0⦌ := ⟨N, (vertex_mem_fibre_iff _ _ _).2 hN⟩
  let M₁ : (commutativeModulesOver.fibreAt q A 1) _⦋0⦌ := ⟨M, (vertex_mem_fibre_iff _ _ _).2 hM⟩
  -- the first member is equivalent to the algebra
  obtain ⟨c, ⟨t⟩⟩ := exists_compStruct e₀ i
  have hc : IsCoCartesianEdge (commutativeModulesOver.proj q A) c.edge :=
    t.d₁ ▸ IsCoCartesianEdge.long_of_triangle h.1 t.simplex (t.d₂.symm ▸ h₀)
      (t.d₀.symm ▸ isCoCartesianEdge_of_isInvertibleEdge h.1 i ((isInvertibleEdge_iff_edge i).1 hi))
  have hqc : (commutativeModulesOver.proj q A).app _ c.edge = (NFin.rho 2 0).edge :=
    (edge_eq_of_compStruct hX ((vertex_mem_fibre_iff _ _ _).1 (regularModule q A).2)
      (f := e₀.map _) (g := i.map _) (k := c.map _) (hi.map _) ⟨t.map _⟩).trans hq₀
  -- the object with the algebra and `N` as members
  obtain ⟨F, hF⟩ := MarkedPointed.exists_isPlacing N₁
  let x : MarkedPointed.{u} :=
    Under.mk (show FinPtd.of.{u} 1 ⟶ FinPtd.of 2 from fun _ => some (1 : Fin 2))
  let r₀ : x ⟶ Under.mk (show FinPtd.of.{u} 1 ⟶ FinPtd.of 1 from fun _ => none) :=
    Under.homMk (FinPtd.rho.{u} 2 0) (funext fun i => by
      change (if (1 : Fin 2) = 0 then some (0 : Fin 1) else none) = none
      decide)
  let r₁ : x ⟶ Under.mk (𝟙 (FinPtd.of.{u} 1)) :=
    Under.homMk (FinPtd.rho.{u} 2 1) (funext fun i => by
      change (if (1 : Fin 2) = 1 then some (0 : Fin 1) else none) = some i
      exact congrArg some (Subsingleton.elim (α := Fin 1) _ _))
  let m : x ⟶ Under.mk (𝟙 (FinPtd.of.{u} 1)) :=
    Under.homMk (FinPtd.fold.{u} 2) (funext fun i =>
      congrArg some (Subsingleton.elim (α := Fin 1) _ _))
  have hc' (e : (nerve MarkedPointed.{u}) _⦋1⦌) := isCoCartesianEdge_of_isPlacing h hF e
  have hp {y : MarkedPointed.{u}} (f : x ⟶ y) : (commutativeModulesOver.proj q A).app _
      ((nerve.edgeMk f).map F).edge = (nerve.edgeMk f.right).edge :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app hF.1 _) _).trans (ComposableArrows.ext₁ rfl rfl
      ((Category.comp_id _).symm.trans (Category.id_comp _).symm))
  have h' : F.app (op ⦋0⦌) (nerveEquiv.symm (Under.mk
      (show FinPtd.of.{u} 1 ⟶ FinPtd.of 1 from fun _ => none))) = (regularModule q A).1 :=
    ((congrArg (F.app _) (nerveEquiv.injective rfl)).trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app hF.unmarked_comp _) (NFin.pt 1))).trans
        (MarkedPointed.regularAlgebra_app_pt_one A)
  let W₂ : (commutativeModulesOver.fibreAt q A 2) _⦋0⦌ := ⟨F.app (op ⦋0⦌) (nerveEquiv.symm x),
    (vertex_mem_fibre_iff _ _ _).2
      ((ConcreteCategory.congr_hom (NatTrans.congr_app hF.1 _) _).trans
        (ComposableArrows.ext₀ rfl))⟩
  have hW₂ : Nonempty (hoObj W₁ ≅ hoObj W₂) :=
    commutativeModulesOver.nonempty_iso_of_members (M := ![regularModule q A, N₁])
      (fun i => match i with
        | 0 => c
        | 1 => e₁)
      (fun i => match i with
        | 0 => ((nerve.edgeMk r₀).map F).ofEq rfl h'
        | 1 => ((nerve.edgeMk r₁).map F).ofEq rfl hF.base_eq)
      (Fin.forall_fin_two.2 ⟨⟨hqc, hc⟩, hq₁, h₁⟩)
      (Fin.forall_fin_two.2 ⟨⟨hp r₀, hc' _⟩, hp r₁, hc' _⟩)
  -- the product of the members
  obtain ⟨G, hG⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration h (NFin.fold 2)
  obtain ⟨a⟩ := hG.nonempty_hoObj_iso h W₁ he hq e.src_eq (y := M₁) e.tgt_eq
  obtain ⟨b⟩ := hG.nonempty_hoObj_iso h W₂ (hc' (nerve.edgeMk m).edge) (hp m)
    ((nerve.edgeMk m).map F).src_eq (y := N₁) (((nerve.edgeMk m).map F).tgt_eq.trans hF.base_eq)
  obtain ⟨w⟩ := hW₂
  exact ⟨(hoFunctor.map (fibre (commutativeModulesOver.proj q A) (NFin.pt 1)).ι).toFunctor.mapIso
    (a.symm ≪≫ (hoFunctor.map G).toFunctor.mapIso w ≪≫ b)⟩

end ComplementaryLemmas
