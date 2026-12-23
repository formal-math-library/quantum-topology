/-
Tests for the Ind-category.
-/
import Canon.AlgebraicTopology.Quasicategory.IndCompletion
import Canon.Lemmas.InfinityCat.PresheafValues
import Canon.Lemmas.SSet.HomSpaceNerve
import Canon.Lemmas.SSet.NerveOp
import Canon.Lemmas.SSet.NerveZeroVertex
import Canon.Lemmas.Quasicategory.PointComma
import Canon.Models.ChaoticNerve.Falsifier
import Canon.Models.PresheafChain
import Canon.Models.PresheafInterval
import Canon.Lemmas.InfinityCat.CardinalFilteredCocone
import Canon.Models.PresheafTruthValues

/-!
# Tests for `SSet.indCategory`

* `Ind_κ(C)` contains every representable presheaf, is closed in `Pre(C)` under small
  `κ`-filtered colimits, lies inside every collection of presheaves with these two properties,
  and is a full subcategory; it grows when `κ` shrinks.
* Representability: the constant presheaf at the point on the nerve of a preorder is
  representable exactly when the preorder has a greatest element. So it is representable on
  `[1]`, and is not on the poset of the subsets with at most one element of a two-element set,
  which has a least element but no greatest one, although it is on the opposite poset.
* On that poset the constant presheaf at the point is not in `Ind_κ(C)` for any `κ`: no
  representable presheaf has values at both maximal elements, a filtered diagram of such
  presheaves avoids one of them throughout, and so does its colimit.
* On the nerve of the natural numbers the constant presheaf at the point is not representable,
  and lies in `Ind_ω`: it is the colimit of the chain of representable presheaves.
* The presheaf with empty values on an ∞-category with an object is not in `Ind_κ(C)`, whereas
  `Ind_κ` of the nerve of `[1]` contains the constant presheaf at the point; the Ind-category
  of the empty ∞-category has no object.
-/

namespace SSet.IndCompletionSanity

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial
  Opposite SimplicialCategory

open PointComma

noncomputable section

variable {C : SSet.{u + 1}} {κ : Cardinal.{u}}

/-- Membership of a presheaf in the Ind-category. -/
theorem mem_iff (hκ : κ.IsRegular) (F : (presheaves.{u} C) _⦋0⦌) :
    F ∈ (indCategory C κ hκ).obj (op ⦋0⦌) ↔ ∀ P : (presheaves.{u} C) _⦋0⦌ → Prop,
      (∀ G, presheaves.IsRepresentable G → P G) →
      (∀ (K : SSet.{u + 1}) (_ : ∀ n, Small.{u} (K.obj n)) (p : K ⟶ presheaves.{u} C)
        (c : (coconeSpace p) _⦋0⦌), IsCardinalFiltered κ K → IsColimitCocone c →
          (∀ k : K _⦋0⦌, P (p.app _ k)) → P (coconeApex c)) →
      P F :=
  vertex_mem_fullSubcomplex_iff_pred _ _

/-- The Ind-category contains the representable presheaves. -/
theorem mem_of_isRepresentable (hκ : κ.IsRegular) {F : (presheaves.{u} C) _⦋0⦌}
    (hF : presheaves.IsRepresentable F) : F ∈ (indCategory C κ hκ).obj (op ⦋0⦌) :=
  (mem_iff hκ F).2 fun _ hP _ => hP F hF

/-- The Ind-category is closed under small `κ`-filtered colimits computed in `Pre(C)`. -/
theorem coconeApex_mem (hκ : κ.IsRegular) {K : SSet.{u + 1}} (hK : ∀ n, Small.{u} (K.obj n))
    {p : K ⟶ presheaves.{u} C} {c : (coconeSpace p) _⦋0⦌} (hf : IsCardinalFiltered κ K)
    (hc : IsColimitCocone c) (hp : ∀ k : K _⦋0⦌, p.app _ k ∈ (indCategory C κ hκ).obj (op ⦋0⦌)) :
    coconeApex c ∈ (indCategory C κ hκ).obj (op ⦋0⦌) :=
  (mem_iff hκ _).2 fun P hP hcl =>
    hcl K hK p c hf hc fun k => (mem_iff hκ _).1 (hp k) P hP hcl

/-- The Ind-category lies inside every collection of presheaves that contains the representables
and is closed under small `κ`-filtered colimits. -/
theorem smallest (hκ : κ.IsRegular) {A : (presheaves.{u} C).Subcomplex}
    (hA : ∀ G, presheaves.IsRepresentable G → G ∈ A.obj (op ⦋0⦌))
    (hcl : ∀ (K : SSet.{u + 1}) (_ : ∀ n, Small.{u} (K.obj n)) (p : K ⟶ presheaves.{u} C)
      (c : (coconeSpace p) _⦋0⦌), IsCardinalFiltered κ K → IsColimitCocone c →
        (∀ k : K _⦋0⦌, p.app _ k ∈ A.obj (op ⦋0⦌)) → coconeApex c ∈ A.obj (op ⦋0⦌))
    {F : (presheaves.{u} C) _⦋0⦌} (hF : F ∈ (indCategory C κ hκ).obj (op ⦋0⦌)) :
    F ∈ A.obj (op ⦋0⦌) :=
  (mem_iff hκ F).1 hF (fun G => G ∈ A.obj (op ⦋0⦌)) hA hcl

/-- The Ind-category is full: a simplex of `Pre(C)` with all vertices in it lies in it. -/
theorem mem_of_vertices (hκ : κ.IsRegular) {n : SimplexCategoryᵒᵖ}
    (σ : (presheaves.{u} C).obj n)
    (h : ∀ f : ⦋0⦌ ⟶ n.unop, (presheaves.{u} C).map f.op σ ∈ (indCategory C κ hκ).obj (op ⦋0⦌)) :
    σ ∈ (indCategory C κ hκ).obj n := fun f => (mem_iff hκ _).1 (h f)

/-- For `κ ≤ κ'`, every `κ'`-filtered colimit is a `κ`-filtered one, so `Ind_κ'(C) ⊆ Ind_κ(C)`. -/
theorem indCategory_antitone {κ' : Cardinal.{u}} (hκ : κ.IsRegular) (hκ' : κ'.IsRegular)
    (h : κ ≤ κ') {F : (presheaves.{u} C) _⦋0⦌}
    (hF : F ∈ (indCategory C κ' hκ').obj (op ⦋0⦌)) : F ∈ (indCategory C κ hκ).obj (op ⦋0⦌) :=
  (mem_iff hκ F).2 fun P hP hcl => (mem_iff hκ' F).1 hF P hP fun K hK p c hf hc hp =>
    hcl K hK p c ⟨hf.1, fun A q hA => hf.2 A q (hA.trans_le (Cardinal.lift_le.2 h))⟩ hc hp

/-! ### Presheaves with all values the point -/

/-- The presheaf with value the point everywhere. -/
def pointPresheaf (C : SSet.{u + 1}) : (presheaves.{u} C) _⦋0⦌ :=
  diagramVertex (const kanComplexNerve.point)

/-- The presheaf with empty values: constant at the empty Kan complex. -/
def constPresheaf (C : SSet.{u + 1}) (x : kanComplexNerve.{u} _⦋0⦌) :
    (presheaves.{u} C) _⦋0⦌ :=
  diagramVertex (const x)

/-- The constant presheaf at the point is representable exactly when `Cᵒᵖ` has an initial
object, that is, when `C` has a final one. -/
theorem isRepresentable_pointPresheaf_iff (C : SSet.{u + 1}) :
    presheaves.IsRepresentable (pointPresheaf C) ↔ ∃ v : C.op _⦋0⦌, IsHomInitial C.op v := by
  obtain ⟨i⟩ := nonempty_comma_point_iso (homOfVertex (pointPresheaf C)) fun a => by
    rw [pointPresheaf, homOfVertex_diagramVertex_eq, const_app_vertex]
  exact ⟨fun ⟨v, hv⟩ => ⟨i.hom.app _ v, (isHomInitial_iff_of_iso i v).2 hv⟩,
    fun ⟨v, hv⟩ => ⟨i.inv.app _ v, (isHomInitial_iff_of_iso i.symm v).2 hv⟩⟩

/-- On the nerve of a preorder, the constant presheaf at the point is representable exactly when
there is a greatest element. -/
theorem isRepresentable_pointPresheaf_nerve_iff (P : Type (u + 1)) [Preorder P] :
    presheaves.IsRepresentable (pointPresheaf.{u} (nerve P)) ↔ ∃ t : P, IsTop t := by
  rw [isRepresentable_pointPresheaf_iff]
  constructor
  · rintro ⟨v, hv⟩
    have hw := (isHomInitial_iff_of_iso (nerveOpIso P) v).2 hv
    obtain ⟨t, ht⟩ := nerveEquiv.symm.surjective ((nerveOpIso P).hom.app _ v)
    rw [← ht, isHomInitial_nerve_iff_isInitial] at hw
    exact ⟨OrderDual.ofDual t, fun a => leOfHom (hw.some.to (OrderDual.toDual a))⟩
  · rintro ⟨t, ht⟩
    have hi : IsHomInitial (nerve Pᵒᵈ) (nerveEquiv.symm (OrderDual.toDual t)) :=
      (isHomInitial_nerve_iff_isInitial (OrderDual.toDual t)).2
        ⟨IsInitial.ofUniqueHom (fun a => homOfLE (show OrderDual.toDual t ≤ a from
          ht (OrderDual.ofDual a))) fun _ _ => Subsingleton.elim _ _⟩
    exact ⟨_, (isHomInitial_iff_of_iso (nerveOpIso P).symm
      (nerveEquiv.symm (OrderDual.toDual t))).2 hi⟩

/-- The poset `[1]`, lifted to the universe of `Pre`. -/
abbrev Interval : Type (u + 1) := ULift.{u + 1} (Fin 2)

/-- The subsets with at most one element of a two-element set. -/
abbrev Cospan : Type (u + 1) := ULift.{u + 1} {s : Finset Bool // s.card ≤ 1}

/-- On `[1]` the constant presheaf at the point is representable, by `1`. -/
theorem isRepresentable_pointPresheaf_interval :
    presheaves.IsRepresentable (pointPresheaf.{u} (nerve Interval.{u})) :=
  (isRepresentable_pointPresheaf_nerve_iff _).2 ⟨⟨1⟩, fun a => Fin.le_last a.down⟩

/-- On the poset with a least element and two maximal ones it is not representable. -/
theorem not_isRepresentable_pointPresheaf_cospan :
    ¬ presheaves.IsRepresentable (pointPresheaf.{u} (nerve Cospan.{u})) := by
  rw [isRepresentable_pointPresheaf_nerve_iff]
  rintro ⟨⟨s, hs⟩, ht⟩
  have h1 : true ∈ s := ht ⟨⟨{true}, le_rfl⟩⟩ (Finset.mem_singleton_self true)
  have h2 : false ∈ s := ht ⟨⟨{false}, le_rfl⟩⟩ (Finset.mem_singleton_self false)
  exact Bool.noConfusion (Finset.card_le_one.1 hs true h1 false h2)

/-- On the opposite poset, which has a greatest element and two minimal ones, it is representable.
So representability is that of presheaves, and not of covariant functors. -/
theorem isRepresentable_pointPresheaf_span :
    presheaves.IsRepresentable (pointPresheaf.{u} (nerve Cospan.{u}ᵒᵈ)) :=
  (isRepresentable_pointPresheaf_nerve_iff _).2 ⟨OrderDual.toDual ⟨⟨∅, Nat.zero_le _⟩⟩, fun a =>
    show (⟨⟨∅, Nat.zero_le _⟩⟩ : Cospan.{u}) ≤ OrderDual.ofDual a from Finset.empty_subset _⟩

/-- So `Ind_κ` of the nerve of `[1]` has an object: the constant presheaf at the point. -/
theorem pointPresheaf_interval_mem (hκ : κ.IsRegular) :
    pointPresheaf.{u} (nerve Interval.{u}) ∈
      (indCategory (nerve Interval.{u}) κ hκ).obj (op ⦋0⦌) :=
  mem_of_isRepresentable hκ isRepresentable_pointPresheaf_interval

/-! ### Presheaves outside the Ind-category -/

/-- A filtered simplicial set has a vertex. -/
theorem nonempty_vertex_of_isCardinalFiltered (hκ : κ.IsRegular) {K : SSet.{u + 1}}
    (hK : IsCardinalFiltered κ K) : Nonempty (K _⦋0⦌) := by
  have hb : ∀ (n : ℕ), IsEmpty (((⊥ : K.Subcomplex) : SSet.{u + 1}).nonDegenerate n) := fun n =>
    ⟨fun x => x.1.2⟩
  have he : IsEmpty (Σ n : ℕ, ((⊥ : K.Subcomplex) : SSet.{u + 1}).nonDegenerate n) :=
    ⟨fun x => (hb x.1).false x.2⟩
  obtain ⟨c⟩ := hK.2 _ (⊥ : K.Subcomplex).ι (by
    rw [Cardinal.mk_eq_zero, Cardinal.lift_zero]
    exact pos_iff_ne_zero.2 fun h => hκ.pos.ne' (Cardinal.lift_eq_zero.1 h))
  exact ⟨coconeApex c⟩

/-- The leg of a cocone at a vertex is an edge to the apex. -/
theorem exists_leg {K X : SSet.{u}} {p : K ⟶ X} (c : (coconeSpace p) _⦋0⦌) (k : K _⦋0⦌) :
    ∃ φ : (Δ[1] : SSet.{u}) ⟶ X, φ.app _ (stdSimplex.obj₀Equiv.symm 0) = p.app _ k ∧
      φ.app _ (stdSimplex.obj₀Equiv.symm 1) = coconeApex c := by
  refine ⟨homOfVertex (ChaoticNerve.evv k (coconeLegs c)), ?_, ?_⟩
  · exact (homOfVertex_app_eq_evalPair _ _).trans (ChaoticNerve.coconeLegs_zero c k)
  · exact (homOfVertex_app_eq_evalPair _ _).trans (ChaoticNerve.coconeLegs_one c k)

/-- A representable presheaf has a value with a vertex. -/
theorem exists_nonempty_valueAt_of_isRepresentable {F : (presheaves.{u} C) _⦋0⦌}
    (hF : presheaves.IsRepresentable F) :
    ∃ c : C _⦋0⦌, Nonempty ((presheaves.valueAt F c) _⦋0⦌) := by
  obtain ⟨v, -⟩ := hF
  obtain ⟨h0, h1⟩ := evalPair_toArrow (const (X := (Δ[0] : SSet.{u + 1})) kanComplexNerve.point.{u})
    (homOfVertex F) v
  obtain ⟨f⟩ := nonempty_hom_of_arrow
    (homOfVertex ((comma.toArrow _ _).app _ v) : Δ[1] ⟶ kanComplexNerve.{u})
  refine ⟨opObjEquiv ((comma.toProd _ _).app _ v).2, ?_⟩
  have e0 : (homOfVertex ((comma.toArrow _ _).app _ v)).app _ (stdSimplex.obj₀Equiv.symm 0) =
      kanComplexNerve.point.{u} :=
    (homOfVertex_app_eq_evalPair _ _).trans (h0.trans (const_app_vertex _ _))
  have e1 : (homOfVertex ((comma.toArrow _ _).app _ v)).app _ (stdSimplex.obj₀Equiv.symm 1) =
      (evalAt kanComplexNerve.{u} ((comma.toProd _ _).app _ v).2).app _ F :=
    ((homOfVertex_app_eq_evalPair _ _).trans h1).trans (evalAt_app_eq_homOfVertex_app _ _).symm
  rw [e0, e1] at f
  refine ⟨f.app _ ?_⟩
  exact stdSimplex.obj₀Equiv.symm 0

/-- Every object of the Ind-category has a value with a vertex. -/
theorem exists_nonempty_valueAt_of_mem (hκ : κ.IsRegular) {F : (presheaves.{u} C) _⦋0⦌}
    (hF : F ∈ (indCategory C κ hκ).obj (op ⦋0⦌)) :
    ∃ c : C _⦋0⦌, Nonempty ((presheaves.valueAt F c) _⦋0⦌) := by
  refine (mem_iff hκ F).1 hF (fun G => ∃ c : C _⦋0⦌, Nonempty ((presheaves.valueAt G c) _⦋0⦌))
    (fun G hG => exists_nonempty_valueAt_of_isRepresentable hG) fun K _ p d hf _ hp => ?_
  obtain ⟨k⟩ := nonempty_vertex_of_isCardinalFiltered hκ hf
  obtain ⟨c, ⟨x⟩⟩ := hp k
  obtain ⟨φ, h0, h1⟩ := exists_leg d k
  obtain ⟨f⟩ := nonempty_hom_of_arrow (φ ≫ evalAt kanComplexNerve.{u} (opObjEquiv.symm c))
  refine ⟨c, ⟨cast ?_ (f.app (op ⦋0⦌) (cast ?_ x))⟩⟩
  · exact congrArg (fun G => (presheaves.valueAt G c) _⦋0⦌) h1
  · exact congrArg (fun G => (presheaves.valueAt G c) _⦋0⦌) h0.symm

/-- A presheaf with empty values is not in the Ind-category. -/
theorem not_mem_of_isEmpty (hκ : κ.IsRegular) {F : (presheaves.{u} C) _⦋0⦌}
    (hF : ∀ c : C _⦋0⦌, IsEmpty ((presheaves.valueAt F c) _⦋0⦌)) :
    F ∉ (indCategory C κ hκ).obj (op ⦋0⦌) := fun h => by
  obtain ⟨c, hc⟩ := exists_nonempty_valueAt_of_mem hκ h
  exact (hF c).false hc.some

/-- Every ∞-category has such a presheaf, the constant one at the empty space, so `Ind_κ(C)` is
never all of `Pre(C)`. -/
theorem exists_not_mem (hκ : κ.IsRegular) :
    ∃ F : (presheaves.{u} C) _⦋0⦌, F ∉ (indCategory C κ hκ).obj (op ⦋0⦌) :=
  ⟨constPresheaf C emptyV, not_mem_of_isEmpty hκ fun c => by
    have h : (const emptyV.{u} : C.op ⟶ kanComplexNerve.{u}).app _ (opObjEquiv.symm c) =
        emptyV.{u} := const_app_vertex _ _
    have hv : presheaves.valueAt (constPresheaf C emptyV.{u}) c = (emptyV.{u}.obj ⟨⟨0⟩⟩).obj :=
      (kanValueAt_diagramVertex _ _).trans
        (congrArg (fun x : kanComplexNerve.{u} _⦋0⦌ => (x.obj ⟨⟨0⟩⟩).obj) h)
    exact ⟨fun x => PEmpty.elim (cast (congrArg (fun Y : SSet.{u} => Y _⦋0⦌) hv) x)⟩⟩

/-- The Ind-category of an ∞-category without objects has no object, although there is a
presheaf on it. -/
theorem not_mem_of_isEmpty_vertices (hκ : κ.IsRegular) [IsEmpty (C _⦋0⦌)]
    (F : (presheaves.{u} C) _⦋0⦌) : F ∉ (indCategory C κ hκ).obj (op ⦋0⦌) :=
  fun h => IsEmpty.false (exists_nonempty_valueAt_of_mem hκ h).choose

/-! ### The point presheaf on the poset with two maximal elements -/

/-- A vertex of the maps out of `Δ⁰` is determined by its value. -/
theorem eq_of_evalPair {B : SSet.{u}} (z : (Δ[0] : SSet.{u}) _⦋0⦌)
    {E E' : ((ihom Δ[0]).obj B) _⦋0⦌} (h : evalPair z E = evalPair z E') : E = E' := by
  apply (homOfVertex_bijective Δ[0] B).1
  apply yonedaEquiv.injective
  have hz : stdSimplex.objEquiv.symm (𝟙 ⦋0⦌) = z :=
    (FinalPoint.stdSimplex_zero_subsingleton _).elim _ _
  exact ((congrArg ((homOfVertex E).app (op ⦋0⦌)) hz).trans
    (homOfVertex_app_eq_evalPair E z)).trans (h.trans
      ((congrArg ((homOfVertex E').app (op ⦋0⦌)) hz).trans
        (homOfVertex_app_eq_evalPair E' z)).symm)

/-- A point of the value of a presheaf at a vertex gives a vertex of its elements over it. -/
theorem exists_elements_over {G : (presheaves.{u} C) _⦋0⦌} (a : C.op _⦋0⦌)
    (x : (kanValueAt G a) _⦋0⦌) :
    ∃ w : (presheaves.elements G) _⦋0⦌, ((comma.toProd _ _).app _ w).2 = a := by
  let f : ptK.{u} ⟶ ((evalAt kanComplexNerve.{u} a).app _ G).obj ⟨⟨0⟩⟩ :=
    ObjectProperty.homMk (yonedaEquiv.symm x)
  let A : Δ[1] ⟶ kanComplexNerve.{u} := yonedaEquiv.symm (strictOfChain (ComposableArrows.mk₁ f))
  have h0 : A.app _ (stdSimplex.obj₀Equiv.symm 0) = kanComplexNerve.point.{u} :=
    vertex_ext _ _ rfl
  have h1 : A.app _ (stdSimplex.obj₀Equiv.symm 1) = (homOfVertex G).app _ a :=
    (vertex_ext (A.app _ (stdSimplex.obj₀Equiv.symm 1))
      ((evalAt kanComplexNerve.{u} a).app _ G) rfl).trans
      (evalAt_app_eq_homOfVertex_app G a)
  let z : (Δ[0] : SSet.{u + 1}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  have hA : ∀ i, evalPair z ((kanComplexNerve.{u}.evVertex i).app _ (diagramVertex A)) =
      A.app _ (stdSimplex.obj₀Equiv.symm i) := fun i =>
    (evalPair_evVertex i z _).trans ((homOfVertex_app_eq_evalPair _ _).symm.trans
      (congrArg (fun φ : Δ[1] ⟶ kanComplexNerve.{u} => φ.app _ (stdSimplex.obj₀Equiv.symm i))
        (homOfVertex_diagramVertex_eq A)))
  have h : (const (diagramVertex A) : (Δ[0] : SSet.{u + 1}) ⟶ _) ≫
      lift (kanComplexNerve.{u}.evVertex 0) (kanComplexNerve.{u}.evVertex 1) =
      lift (𝟙 _) (const a) ≫
        ((const kanComplexNerve.point ≫ kanComplexNerve.{u}.toEHomStdSimplexZero) ⊗ₘ
          (homOfVertex G ≫ kanComplexNerve.{u}.toEHomStdSimplexZero)) := by
    apply CartesianMonoidalCategory.hom_ext
    · refine ((Category.assoc _ _ _).trans (congrArg _ (lift_fst _ _))).trans (Eq.trans ?_
        ((Category.assoc _ _ _).trans ((congrArg _ (tensorHom_fst _ _)).trans
          ((lift_fst_assoc _ _ _).trans (Category.id_comp _)))).symm)
      exact (const_comp _ _).trans ((congrArg const (eq_of_evalPair z
        ((hA 0).trans (h0.trans (evalPair_toEHom z _).symm)))).trans (const_comp _ _).symm)
    · refine ((Category.assoc _ _ _).trans (congrArg _ (lift_snd _ _))).trans (Eq.trans ?_
        ((Category.assoc _ _ _).trans ((congrArg _ (tensorHom_snd _ _)).trans
          (lift_snd_assoc _ _ _))).symm)
      exact (const_comp _ _).trans ((congrArg const (eq_of_evalPair z
        ((hA 1).trans (h1.trans (evalPair_toEHom z _).symm)))).trans
          (const_comp a (homOfVertex G ≫ kanComplexNerve.{u}.toEHomStdSimplexZero)).symm)
  refine ⟨(pullback.lift _ _ h).app _ z, ?_⟩
  have hs : pullback.lift _ _ h ≫ comma.toProd _ _ = lift (𝟙 _) (const a) :=
    pullback.lift_snd _ _ h
  exact (congrArg Prod.snd (congrArg (fun φ => φ.app (op ⦋0⦌) z) hs)).trans (const_app_vertex a z)

/-- The element of `Cospan` at a vertex of the opposite of its nerve. -/
def cospanPt (z : (nerve Cospan.{u}).op _⦋0⦌) : Cospan.{u} := nerveEquiv (opObjEquiv z)

/-- The vertex of the opposite nerve at a singleton. -/
def topVertex (b : Bool) : (nerve Cospan.{u}).op _⦋0⦌ :=
  opObjEquiv.symm (nerveEquiv.symm ⟨⟨{b}, le_rfl⟩⟩)

/-- The element at `topVertex b` is the singleton. -/
theorem cospanPt_topVertex (b : Bool) : cospanPt (topVertex.{u} b) = ⟨⟨{b}, le_rfl⟩⟩ :=
  (congrArg nerveEquiv (Equiv.apply_symm_apply opObjEquiv _)).trans
    (Equiv.apply_symm_apply nerveEquiv _)

/-- An edge of the opposite nerve goes down in the poset. -/
theorem cospanPt_edge_le (e : (nerve Cospan.{u}).op _⦋1⦌) :
    cospanPt ((nerve Cospan.{u}).op.δ 0 e) ≤ cospanPt ((nerve Cospan.{u}).op.δ 1 e) := by
  rw [cospanPt, cospanPt, op_δ, op_δ, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact leOfHom ((opObjEquiv e).map' 0 1)

/-- A maximal element is only below itself. -/
theorem eq_singleton_of_le {b : Bool} {t : Cospan.{u}} (h : ⟨⟨{b}, le_rfl⟩⟩ ≤ t) :
    t = ⟨⟨{b}, le_rfl⟩⟩ := by
  obtain ⟨⟨t, ht⟩⟩ := t
  have hb : b ∈ t := h (Finset.mem_singleton_self b)
  exact ULift.ext _ _ (Subtype.ext (Finset.eq_singleton_iff_unique_mem.2
    ⟨hb, fun x hx => Finset.card_le_one.1 ht x hx b hb⟩))

/-- A representable presheaf on `Cospan` has no values at both maximal elements. -/
theorem not_nonempty_both_of_isRepresentable {G : (presheaves.{u} (nerve Cospan.{u})) _⦋0⦌}
    (hG : presheaves.IsRepresentable G) :
    ∃ b : Bool, IsEmpty ((kanValueAt G (topVertex b)) _⦋0⦌) := by
  by_contra hn
  simp only [not_exists, not_isEmpty_iff] at hn
  obtain ⟨v, hv⟩ := hG
  have hle : ∀ b : Bool, ⟨⟨{b}, le_rfl⟩⟩ ≤ cospanPt ((comma.toProd _ _).app _ v).2 := fun b => by
    obtain ⟨x⟩ := hn b
    obtain ⟨w, hw⟩ := exists_elements_over (topVertex b) x
    obtain ⟨e⟩ := IsHomInitial.nonempty_edge hv w
    have h := cospanPt_edge_le (e.map (comma.toProd _ _ ≫ snd _ _)).edge
    rw [(e.map _).src_eq, (e.map _).tgt_eq] at h
    exact (cospanPt_topVertex b).symm.trans_le (hw ▸ h)
  have := (eq_singleton_of_le (hle true)).symm.trans (eq_singleton_of_le (hle false))
  exact Bool.noConfusion (Finset.singleton_injective (congrArg (fun t : Cospan => t.down.1) this))

/-- Two vertices of a filtered simplicial set have edges to a common one. -/
theorem exists_edges_of_isCardinalFiltered (hκ : κ.IsRegular) {K : SSet.{u + 1}}
    (hK : IsCardinalFiltered κ K) (k : Bool → K _⦋0⦌) :
    ∃ l : K _⦋0⦌, ∀ b, ∃ φ : (Δ[1] : SSet.{u + 1}) ⟶ K,
      φ.app _ (stdSimplex.obj₀Equiv.symm 0) = k b ∧
        φ.app _ (stdSimplex.obj₀Equiv.symm 1) = l := by
  let A : SSet.{u + 1} := (Functor.const SimplexCategoryᵒᵖ).obj (ULift.{u + 1} Bool)
  let q : A ⟶ K :=
    { app := fun n => ↾fun s : ULift.{u + 1} Bool =>
        K.map (SimplexCategory.const n.unop ⦋0⦌ 0).op (k s.down)
      naturality := fun n m φ => by
        ext s
        change K.map _ (k s.down) = K.map φ (K.map _ (k s.down))
        rw [← Functor.map_comp_apply]
        rfl }
  have hd : ∀ n, ∀ x : A.nonDegenerate n, n = 0 := fun n x => by
    by_contra hn
    exact x.2 ((A.mem_degenerate_iff x.1).2 ⟨0, Nat.pos_of_ne_zero hn,
      SimplexCategory.const _ ⦋0⦌ 0, SimplexCategory.epi_iff_surjective.2
        (fun i => ⟨0, Subsingleton.elim (α := Fin 1) _ _⟩), ⟨x.1, rfl⟩⟩)
  have hi : Function.Injective
      (fun x : Σ n, A.nonDegenerate n => (x.2.1 : ULift.{u + 1} Bool)) := by
    rintro ⟨n, x⟩ ⟨m, y⟩ h
    obtain rfl := hd n x
    obtain rfl := hd m y
    exact congrArg (Sigma.mk 0) (Subtype.ext h)
  obtain ⟨c⟩ := hK.2 A q ((Cardinal.lift_le.2 (Cardinal.mk_le_of_injective hi)).trans_lt (by
    refine lt_of_lt_of_le ?_ (Cardinal.lift_le.2 hκ.aleph0_le)
    simp))
  refine ⟨coconeApex c, fun b => ?_⟩
  obtain ⟨φ, h0, h1⟩ := exists_leg c (⟨b⟩ : ULift.{u + 1} Bool)
  refine ⟨φ, h0.trans ?_, h1⟩
  change K.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op (k b) = k b
  rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ (0 : Fin 1) = 𝟙 _ from
    SimplexCategory.Hom.ext_zero_left _ _ rfl, op_id, K.map_id]
  rfl

/-- The constant presheaf at the point on the poset with two maximal elements lies in the
Ind-category for no `κ`, although it has a point in every value. -/
theorem pointPresheaf_cospan_not_mem (hκ : κ.IsRegular) :
    pointPresheaf.{u} (nerve Cospan.{u}) ∉
      (indCategory (nerve Cospan.{u}) κ hκ).obj (op ⦋0⦌) := by
  intro h
  obtain ⟨b, hb⟩ := (mem_iff hκ _).1 h
    (fun G => ∃ b : Bool, IsEmpty ((kanValueAt G (topVertex b)) _⦋0⦌))
    (fun G => not_nonempty_both_of_isRepresentable) fun K _ p c hf hc hp => by
      by_contra hn
      simp only [not_exists] at hn
      have hk : ∀ b, ∃ k : K _⦋0⦌, Nonempty ((kanValueAt (p.app _ k) (topVertex b)) _⦋0⦌) :=
        fun b => by
          by_contra hno
          simp only [not_exists, not_nonempty_iff] at hno
          refine hn b (TruthValues.isEmpty_valueAt_coconeApex hc (fun z => z ≠ topVertex b)
            (fun e h h0 => h ?_) (fun k z hz => not_not.1 hz ▸ hno k) _ (not_not.2 rfl))
          have hl := cospanPt_edge_le e
          rw [h0, cospanPt_topVertex] at hl
          exact opObjEquiv.injective (nerveEquiv.injective ((eq_singleton_of_le hl).trans
            (cospanPt_topVertex b).symm))
      choose k hk using hk
      obtain ⟨l, hl⟩ := exists_edges_of_isCardinalFiltered hκ hf k
      obtain ⟨b, hb⟩ := hp l
      obtain ⟨φ, h0, h1⟩ := hl b
      obtain ⟨g⟩ := nonempty_hom_of_arrow (φ ≫ p ≫ evalAt kanComplexNerve.{u} (topVertex b))
      obtain ⟨x⟩ := hk b
      have y := g.app _ (cast (congrArg (fun m => (kanValueAt (p.app _ m) (topVertex b)) _⦋0⦌)
        h0.symm) x)
      exact hb.false (cast (congrArg (fun m => (kanValueAt (p.app _ m) (topVertex b)) _⦋0⦌) h1) y)
  rw [pointPresheaf, kanValueAt_diagramVertex, const_app_vertex] at hb
  exact hb.false (stdSimplex.obj₀Equiv.symm 0 : (Δ[0] : SSet.{u}) _⦋0⦌)

/-! ### The point presheaf on the natural numbers -/

/-- On the natural numbers the constant presheaf at the point is not representable. -/
theorem not_isRepresentable_pointPresheaf_chain :
    ¬ presheaves.IsRepresentable (pointPresheaf.{u} PresheafChain.N.{u}) := by
  rw [isRepresentable_pointPresheaf_nerve_iff]
  rintro ⟨⟨t⟩, ht⟩
  exact absurd (show t + 1 ≤ t from ht ⟨t + 1⟩) (by omega)

/-- The presheaves of the chain are representable. -/
theorem isRepresentable_chain (k : PresheafChain.N.{u} _⦋0⦌) :
    presheaves.IsRepresentable (PresheafChain.chain.app _ k) :=
  PresheafChain.exists_isHomInitial_elements k

/-- The natural numbers are filtered. -/
theorem isCardinalFiltered_chain :
    IsCardinalFiltered Cardinal.aleph0.{u} PresheafChain.N.{u} := by
  refine (isCardinalFiltered_nerve_iff_bddAbove _).2 fun S hS => ?_
  have : Finite S := (hasCardinalLT_aleph0_iff S).1 hS
  exact S.toFinite.bddAbove

/-- The simplices of the nerve of the natural numbers form small sets. -/
theorem small_chain (n : SimplexCategoryᵒᵖ) : Small.{u} (PresheafChain.N.{u}.obj n) :=
  small_of_injective (f := fun σ : PresheafChain.N.{u}.obj n =>
    (⟨fun i => (σ.obj i).down⟩ : ULift.{u} (Fin (n.unop.len + 1) → ℕ)))
    fun σ τ h => nerve.ext_of_isThin (funext fun i =>
      ULift.ext _ _ (congrFun (congrArg ULift.down h) i))

/-- **A member that is not representable**: on the natural numbers the constant presheaf at the
point lies in `Ind_ω`, as the colimit of a chain of representable presheaves. -/
theorem pointPresheaf_chain_mem :
    pointPresheaf.{u} PresheafChain.N.{u} ∈
      (indCategory PresheafChain.N.{u} Cardinal.aleph0 Cardinal.isRegular_aleph0).obj (op ⦋0⦌) := by
  obtain ⟨c, hc, ha⟩ := PresheafChain.exists_colimit_chain.{u}
  rw [pointPresheaf, ← ha]
  exact coconeApex_mem _ small_chain isCardinalFiltered_chain hc fun k =>
    mem_of_isRepresentable _ (isRepresentable_chain k)

/-- So the Ind-category is larger than the representable presheaves. -/
theorem exists_mem_not_isRepresentable :
    ∃ F : (presheaves.{u} (nerve (ULift.{u + 1} ℕ))) _⦋0⦌,
      F ∈ (indCategory (nerve (ULift.{u + 1} ℕ)) Cardinal.aleph0
          Cardinal.isRegular_aleph0).obj (op ⦋0⦌) ∧
        ¬ presheaves.IsRepresentable F :=
  ⟨_, pointPresheaf_chain_mem, not_isRepresentable_pointPresheaf_chain⟩

end

end SSet.IndCompletionSanity
