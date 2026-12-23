/-
Final classes of families on arrows from final ones on the slices.
-/
import Canon.Lemmas.InfinityCat.PointedObjectsZero
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.IntervalFilling
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.Transport

/-!
# Final families on arrows

Let classes of families with given value at a vertex of the parameters be given on the arrows out
of each object of `C` and on all arrows out of values of `F : C ⟶ D`, such that maps of the
slices over the targets keep them.  If each class on a slice has a final member and the families
that restrict to these are in the class on all arrows, that class has a final member, restricting
to them (compare Lurie, *Higher topos theory*, 4.3.2.15, with the slices for the fibres).

## Main results

* `FieldTheoryResults.DefectTriple.Squares.exists_arrows_family`.
* `FieldTheoryResults.DefectTriple.Squares.exists_final_arrows`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite InfinityCat

noncomputable section

namespace FieldTheoryResults.DefectTriple.Squares

variable {C D P₀ X S : SSet.{u}} {F : C ⟶ D}

/-! ### Extensions of families of relative sections -/

/-- A family of relative sections on a simplicial subset with all vertices extends, if the last
vertices of the simplices outside give strongly final sections. -/
theorem exists_extension_relativeSections {A W V S K : SSet.{u}} {q : V ⟶ S} {v : W ⟶ S}
    {P : (W ⟶ V) → Prop} {m : A ⟶ W} {B : A ⟶ V} (T : K.Subcomplex)
    (hT : ∀ t : K _⦋0⦌, t ∈ T.obj _) (j : W ⊗ (T : SSet.{u}) ⟶ V)
    (hjq : j ≫ q = fst _ _ ≫ v) (hjm : m ▷ _ ≫ j = fst _ _ ≫ B)
    (hjP : ∀ t, P (lift (𝟙 W) (SSet.const t) ≫ j))
    (hfin : ∀ (n : ℕ) (b : K _⦋n + 1⦌), b ∉ T.obj _ → ∃ z, IsStronglyFinal z ∧
      lift (𝟙 W) (SSet.const (⟨K.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ (Fin.last (n + 1))).op b,
        hT _⟩ : (T : SSet.{u}) _⦋0⦌)) ≫ j =
      lift (𝟙 W) (SSet.const z) ≫ uncurry (relativeSections q v P m B).ι) :
    ∃ E : W ⊗ K ⟶ V, W ◁ T.ι ≫ E = j ∧ E ≫ q = fst _ _ ≫ v ∧ m ▷ K ≫ E = fst _ _ ≫ B := by
  let Y := relativeSections q v P m B
  let jY : (T : SSet.{u}) ⟶ (Y : SSet.{u}) :=
    Subcomplex.lift (curry j) (range_curry_le_relativeSections j hjq hjm hjP)
  obtain ⟨E, hE⟩ := exists_extension_of_isStronglyFinal T hT jY fun n b _ hb => by
    obtain ⟨z, hz, e⟩ := hfin n b hb
    refine Eq.mp (congrArg IsStronglyFinal (Subtype.ext ?_)) hz
    refine (homVertexEquiv W V).symm.injective ?_
    change (homVertexEquiv W V).symm (Y.ι.app _ z) = (homVertexEquiv W V).symm ((curry j).app _ _)
    refine (homVertexEquiv_symm_app_eq_lift_comp_uncurry Y.ι z).trans (e.symm.trans ?_)
    refine Eq.trans ?_ (homVertexEquiv_symm_app_eq_lift_comp_uncurry (curry j) _).symm
    rw [uncurry_curry]
  refine ⟨uncurry (E ≫ Y.ι), ?_, ?_, ?_⟩
  · rw [← uncurry_natural_left, reassoc_of% hE, Subcomplex.lift_ι, uncurry_curry]
  · rw [uncurry_natural_left, Category.assoc, uncurry_relativeSections_comp,
      whiskerLeft_fst_assoc]
  · rw [uncurry_natural_left, ← whisker_exchange_assoc, whiskerRight_uncurry_relativeSections,
      whiskerLeft_fst_assoc]

variable (u : P₀ ⊗ D ⟶ S) (q : X ⟶ S) (m : P₀ _⦋0⦌) (B : D ⟶ X)

/-- The families on `L` of a class, over the targets and `B` at the chosen vertex. -/
abbrev classSections {L : SSet.{u}} (t : L ⟶ D) (Pr : (P₀ ⊗ L ⟶ X) → Prop) :
    ((ihom (P₀ ⊗ L)).obj X).Subcomplex :=
  relativeSections q (P₀ ◁ t ≫ u) Pr (lift (SSet.const m) (𝟙 L)) (t ≫ B)

/-- Exchange of two variables. -/
abbrev exchange (P L Z : SSet.{u}) : (P ⊗ L) ⊗ Z ⟶ (P ⊗ Z) ⊗ L :=
  lift (lift (fst _ _ ≫ fst _ _) (snd _ _)) (fst _ _ ≫ snd _ _)

/-- The parameters over a simplicial subset and at the chosen vertex. -/
abbrev pointedParams {L : SSet.{u}} (L' : L.Subcomplex) : (P₀ ⊗ L).Subcomplex :=
  (Subcomplex.range (SSet.const m : (Δ[0] : SSet.{u}) ⟶ P₀)).unionProd L'

variable {u q m B}

theorem const_app_eq {Z : SSet.{u}} {d} {p : P₀.obj d}
    (hp : p ∈ (Subcomplex.range (SSet.const m : (Δ[0] : SSet.{u}) ⟶ P₀)).obj d) (z : Z.obj d) :
    p = (SSet.const m : Z ⟶ P₀).app d z := by
  obtain ⟨x, rfl⟩ := hp
  rfl

theorem const_app_mem {Z : SSet.{u}} (d) (z : Z.obj d) :
    (SSet.const m : Z ⟶ P₀).app d z ∈
      (Subcomplex.range (SSet.const m : (Δ[0] : SSet.{u}) ⟶ P₀)).obj d :=
  ⟨(SSet.stdSimplex.isTerminalObj₀.from _).app d z, rfl⟩

/-- A family on a simplicial subset of the parameters and `B` at the chosen vertex glue. -/
theorem exists_pointed_family (hB : B ≫ q = lift (SSet.const m) (𝟙 D) ≫ u) {L : SSet.{u}}
    (L' : L.Subcomplex) (G₀ : (P₀ ⊗ arrowsFrom F) ⊗ (L' : SSet.{u}) ⟶ X)
    (hG₀ : G₀ ≫ q = fst _ _ ≫ P₀ ◁ arrowsFrom.π F ≫ u)
    (hG₀m : lift (SSet.const m) (𝟙 (arrowsFrom F)) ▷ _ ≫ G₀ =
      fst _ _ ≫ arrowsFrom.π F ≫ B) :
    ∃ H : (pointedParams m L' : SSet.{u}) ⊗ arrowsFrom F ⟶ X,
      H ≫ q = ((pointedParams m L').ι ⊗ₘ arrowsFrom.π F) ≫ exchange P₀ L D ≫ fst _ _ ≫ u ∧
      (∀ d (p : P₀.obj d) (l : (L' : SSet.{u}).obj d) (a : (arrowsFrom F).obj d) hx,
        H.app d (⟨(p, l.1), hx⟩, a) = G₀.app d ((p, a), l)) ∧
      ∀ d (l : L.obj d) (a : (arrowsFrom F).obj d) hx,
        H.app d (⟨((SSet.const m : L ⟶ P₀).app d l, l), hx⟩, a) =
          B.app d ((arrowsFrom.π F).app d a) := by
  let P' := pointedParams m L'
  let A : ((P' : SSet.{u}) ⊗ arrowsFrom F).Subcomplex :=
    L'.preimage (fst _ _ ≫ P'.ι ≫ snd _ _)
  let toL : (A : SSet.{u}) ⟶ (L' : SSet.{u}) :=
    Subcomplex.lift (A.ι ≫ fst _ _ ≫ P'.ι ≫ snd _ _) (by
      rintro d _ ⟨x, rfl⟩
      exact x.2)
  let atm : L ⊗ arrowsFrom F ⟶ (P' : SSet.{u}) ⊗ arrowsFrom F :=
    lift (Subcomplex.lift (lift (SSet.const m) (fst _ _)) (by
      rintro d _ ⟨x, rfl⟩
      exact (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr (const_app_mem d x)))) (snd _ _)
  obtain ⟨G', hG'A, hG'm⟩ := exists_desc_family (ι := Unit) A ⊤ le_top (fun _ => atm)
    (lift (lift (A.ι ≫ fst _ _ ≫ P'.ι ≫ fst _ _) (A.ι ≫ snd _ _)) toL ≫ G₀)
    (fun _ => snd _ _ ≫ arrowsFrom.π F ≫ B)
    (fun _ _ _ => trivial)
    (fun d ⟨⟨⟨p, l⟩, hx⟩, a⟩ _ hA => by
      obtain hl | hp := (Subcomplex.mem_unionProd_iff _ _ _).1 hx
      · exact absurd hl hA
      · exact ⟨(), (l, a), Prod.ext (Subtype.ext (Prod.ext (const_app_eq hp l).symm rfl)) rfl⟩)
    (fun _ d ⟨l, a⟩ hl => (ConcreteCategory.congr_hom (NatTrans.congr_app hG₀m d)
      ((a, ⟨l, hl⟩) : (arrowsFrom F ⊗ (L' : SSet.{u})).obj d) :).symm)
    (fun _ _ d ⟨l, a⟩ ⟨l', a'⟩ e _ => by
      obtain rfl : a = a' := congrArg Prod.snd e
      rfl)
  let top : (P' : SSet.{u}) ⊗ arrowsFrom F ⟶ ((⊤ : ((P' : SSet.{u}) ⊗ arrowsFrom F).Subcomplex) :
      SSet.{u}) := Subcomplex.lift (𝟙 _) le_top
  have hL : ∀ d (p : P₀.obj d) (l : (L' : SSet.{u}).obj d) (a : (arrowsFrom F).obj d) hx,
      (top ≫ G').app d (⟨(p, l.1), hx⟩, a) = G₀.app d ((p, a), l) := fun d p l a hx =>
    (ConcreteCategory.congr_hom (NatTrans.congr_app hG'A d)
      (⟨(⟨(p, l.1), hx⟩, a), l.2⟩ : (A : SSet.{u}).obj d) :)
  have hm : ∀ d (l : L.obj d) (a : (arrowsFrom F).obj d) hx,
      (top ≫ G').app d (⟨((SSet.const m : L ⟶ P₀).app d l, l), hx⟩, a) =
        B.app d ((arrowsFrom.π F).app d a) :=
    fun d l a _ => hG'm () d ((l, a) : (L ⊗ arrowsFrom F).obj d)
  refine ⟨top ≫ G', ?_, hL, hm⟩
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun ⟨⟨⟨p, l⟩, hx⟩, a⟩ => ?_
  obtain hl | hp := (Subcomplex.mem_unionProd_iff _ _ _).1 hx
  · refine (congrArg (q.app d) (hL d p ⟨l, hl⟩ a hx)).trans ?_
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app hG₀ d)
      (((p, a), ⟨l, hl⟩) : ((P₀ ⊗ arrowsFrom F) ⊗ (L' : SSet.{u})).obj d) :)
  · obtain rfl : p = (SSet.const m : L ⟶ P₀).app d l := const_app_eq hp l
    refine (congrArg (q.app d) (hm d l a hx)).trans ?_
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app hB d) ((arrowsFrom.π F).app d a) :)

variable (Pσ : ∀ σ : (Δ[0] : SSet.{u}) ⟶ C, (P₀ ⊗ cells F σ ⟶ X) → Prop) {L : SSet.{u}}
  (h : ∀ σ, L ⟶ (classSections u q m B (altSlice.forget (σ ≫ F)) (Pσ σ) : SSet.{u}))

/-- A member of a family of sections is the family at the parameter. -/
theorem lift_const_uncurry (σ : (Δ[0] : SSet.{u}) ⟶ C) (l : L _⦋0⦌) :
    lift (𝟙 _) (SSet.const ((h σ).app _ l)) ≫ uncurry (Subcomplex.ι _) =
      lift (lift (fst _ _) (SSet.const l)) (snd _ _) ≫ exchange P₀ L (cells F σ) ≫
        uncurry (h σ ≫ Subcomplex.ι _) := by
  rw [uncurry_natural_left, ← Category.assoc (lift (lift (fst _ _) _) _),
    ← Category.assoc (_ ≫ exchange _ _ _)]
  refine congrArg (· ≫ uncurry _) ?_
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun _ => ?_
    rfl
  · rw [lift_snd, Category.assoc, whiskerLeft_snd, ← const_comp]
    refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun _ => ?_
    rfl

/-- **The boundaries of given families fill**, when those outside the given parameters end in
strongly final sections. -/
theorem hasFills_of_isStronglyFinal
    (htr : ∀ σ σ' (e : cells F σ ⟶ cells F σ') g, e ≫ altSlice.forget _ = altSlice.forget _ →
      g ≫ q = P₀ ◁ altSlice.forget _ ≫ u → Pσ σ' g → Pσ σ (P₀ ◁ e ≫ g))
    (L' : L.Subcomplex) (H₀ : (pointedParams m L' : SSet.{u}) ⊗ arrowsFrom F ⟶ X)
    (hm : ∀ d (l : L.obj d) (a : (arrowsFrom F).obj d) hx,
      H₀.app d (⟨((SSet.const m : L ⟶ P₀).app d l, l), hx⟩, a) =
        B.app d ((arrowsFrom.π F).app d a))
    (hlast : ∀ σ (n : ℕ) (x : L _⦋n⦌), x ∉ L'.obj _ → IsStronglyFinal
      ((h σ).app _ (L.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ (Fin.last n)).op x))) :
    HasFills (F := F) (exchange P₀ L D ≫ fst _ _ ≫ u) q (pointedParams m L') H₀
      fun σ => exchange P₀ L _ ≫ uncurry (h σ ≫ Subcomplex.ι _) := by
  intro k σ f hf ⟨a, haπ, hfa⟩ hvert hlst
  let T : ((Δ[k + 1] : SSet.{u}) ⊗ L).Subcomplex :=
    (∂Δ[k + 1] : (Δ[k + 1] : SSet.{u}).Subcomplex).unionProd L'
  let toBdry : (P₀ ⊗ cells F σ) ⊗ (T : SSet.{u}) ⟶
      (cellBoundary F (pointedParams m L') (k + 1) σ : SSet.{u}) :=
    Subcomplex.lift (lift (lift (fst _ _ ≫ fst _ _) (snd _ _ ≫ T.ι ≫ snd _ _))
      (lift (snd _ _ ≫ T.ι ≫ fst _ _) (fst _ _ ≫ snd _ _))) (by
      rintro d _ ⟨⟨⟨p, c⟩, ⟨⟨x, l⟩, hx⟩⟩, rfl⟩
      obtain hl | hx := (Subcomplex.mem_unionProd_iff _ _ _).1 hx
      · exact (Subcomplex.mem_unionProd_iff _ _ _).2
          (Or.inr ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl hl)))
      · exact (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl hx))
  have hjq : (toBdry ≫ f) ≫ q = fst _ _ ≫ P₀ ◁ altSlice.forget (σ ≫ F) ≫ u := by
    rw [Category.assoc, hf]
    refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun _ => ?_
    rfl
  have hjm : lift (SSet.const m) (𝟙 _) ▷ (T : SSet.{u}) ≫ toBdry ≫ f =
      fst _ _ ≫ altSlice.forget (σ ≫ F) ≫ B := by
    refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun ⟨c, t⟩ => ?_
    let y : (cells F σ ⊗ (T : SSet.{u})).obj d := (c, t)
    refine (hfa d (toBdry.app d ((lift (SSet.const m) (𝟙 _) ▷ (T : SSet.{u})).app d y))
      ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr (const_app_mem d c)))).trans ?_
    refine (hm d t.1.2 (a.app d (t.1.1, c)) _).trans ?_
    exact congrArg (B.app d) (ConcreteCategory.congr_hom (NatTrans.congr_app haπ d)
      ((t.1.1, c) : ((Δ[k + 1] : SSet.{u}) ⊗ cells F σ).obj d) :)
  have hvtx : ∀ (i : Fin (k + 2)) (σ' : (Δ[0] : SSet.{u}) ⟶ C) (e : cells F σ ⟶ cells F σ'),
      vertexPart (pointedParams m L') σ i ≫ f =
        (P₀ ⊗ L) ◁ e ≫ exchange P₀ L _ ≫ uncurry (h σ' ≫ Subcomplex.ι _) →
      ∀ l ht, lift (𝟙 _) (SSet.const (⟨(stdSimplex.obj₀Equiv.symm i, l), ht⟩ :
          (T : SSet.{u}) _⦋0⦌)) ≫ toBdry ≫ f =
        P₀ ◁ e ≫ lift (𝟙 _) (SSet.const ((h σ').app _ l)) ≫ uncurry (Subcomplex.ι _) := by
    intro i σ' e hve l ht
    rw [lift_const_uncurry]
    refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun ⟨p, c⟩ => ?_
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app hve d)
      (((p, (SSet.const l : cells F σ ⟶ L).app d c), c) : ((P₀ ⊗ L) ⊗ cells F σ).obj d) :)
  have hTv : ∀ t : ((Δ[k + 1] : SSet.{u}) ⊗ L) _⦋0⦌, t ∈ T.obj _ := fun ⟨x, l⟩ => by
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective x
    exact (Subcomplex.mem_unionProd_iff _ _ _).2
      (Or.inr (vertex_mem_boundary i (stdSimplex.obj₀Equiv.symm 0)))
  obtain ⟨E, hET, hEq, hEm⟩ := exists_extension_relativeSections
    (v := P₀ ◁ altSlice.forget (σ ≫ F) ≫ u) (P := Pσ σ)
    (m := lift (SSet.const m) (𝟙 (cells F σ))) (B := altSlice.forget (σ ≫ F) ≫ B)
    T hTv (toBdry ≫ f) hjq hjm (fun ⟨⟨x, l⟩, ht⟩ => by
      obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective x
      obtain ⟨σ', e, he, hve⟩ := hvert i
      obtain ⟨hP, hPq⟩ := relativeSections_vertex ((h σ').app _ l)
      exact Eq.mpr (congrArg (Pσ σ) (hvtx i σ' e hve l ht)) (htr σ σ' e _ he hPq hP))
    fun n b hb => by
      have hb₁ : b.1 ∉ (∂Δ[k + 1] : (Δ[k + 1] : SSet.{u}).Subcomplex).obj _ := fun h =>
        hb ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr h))
      have hsurj : stdSimplex.asOrderHom b.1 (Fin.last (n + 1)) = Fin.last (k + 1) := by
        obtain ⟨i, hi⟩ := not_not.1 hb₁ (Fin.last (k + 1))
        exact le_antisymm (Fin.le_last _)
          (hi.ge.trans ((stdSimplex.asOrderHom b.1).monotone (Fin.le_last i)))
      refine ⟨_, hlast σ (n + 1) b.2
        (fun h => hb ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl h))), ?_⟩
      refine Eq.trans ?_ ((hvtx (Fin.last (k + 1)) σ (𝟙 _) (hlst.trans (by
        rw [MonoidalCategory.whiskerLeft_id, Category.id_comp])) _ (hTv _)).trans (by
          rw [MonoidalCategory.whiskerLeft_id, Category.id_comp]))
      refine congrArg (fun t => lift (𝟙 _) (SSet.const t) ≫ toBdry ≫ f)
        (Subtype.ext (Prod.ext ?_ rfl))
      exact SSet.stdSimplex.ext _ _ fun _ => hsurj
  refine ⟨lift (lift (fst _ _ ≫ fst _ _) (snd _ _ ≫ snd _ _))
    (lift (snd _ _ ≫ fst _ _) (fst _ _ ≫ snd _ _)) ≫ E, ?_, ?_⟩
  · refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun ⟨⟨⟨p, l⟩, x, c⟩, hx⟩ => ?_
    by_cases ht : (x, l) ∈ T.obj d
    · exact (ConcreteCategory.congr_hom (NatTrans.congr_app hET d)
        (((p, c), ⟨(x, l), ht⟩) : ((P₀ ⊗ cells F σ) ⊗ (T : SSet.{u})).obj d) :)
    · have hp : p ∈ (Subcomplex.range (SSet.const m : (Δ[0] : SSet.{u}) ⟶ P₀)).obj d := by
        rcases (Subcomplex.mem_unionProd_iff _ _ _).1 hx with h | h
        · exact absurd ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr h)) ht
        · exact ((Subcomplex.mem_unionProd_iff _ _ _).1 h).resolve_left
            fun h => ht ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl h))
      obtain rfl : p = (SSet.const m : L ⟶ P₀).app d l := const_app_eq hp l
      refine Eq.trans ?_ (((hfa d ⟨_, hx⟩ ((Subcomplex.mem_unionProd_iff _ _ _).2
        (Or.inr hp))).trans (hm d l (a.app d (x, c)) _)).trans (congrArg (B.app d)
          (ConcreteCategory.congr_hom (NatTrans.congr_app haπ d)
            ((x, c) : ((Δ[k + 1] : SSet.{u}) ⊗ cells F σ).obj d) :))).symm
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app hEm d)
        ((c, (x, l)) : (cells F σ ⊗ ((Δ[k + 1] : SSet.{u}) ⊗ L)).obj d) :)
  · refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun ⟨⟨p, l⟩, x, c⟩ => ?_
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app hEq d)
      (((p, c), (x, l)) : ((P₀ ⊗ cells F σ) ⊗ ((Δ[k + 1] : SSet.{u}) ⊗ L)).obj d) :)

variable {Pσ}

/-- **A family on all arrows that restricts to given families on the slices**, extending a given
one on a simplicial subset of the parameters outside which the last vertices give finals. -/
theorem exists_arrows_family [Quasicategory D] [Quasicategory S] [InnerFibration q]
    (hB : B ≫ q = lift (SSet.const m) (𝟙 D) ≫ u)
    (htr : ∀ σ σ' (e : cells F σ ⟶ cells F σ') g, e ≫ altSlice.forget _ = altSlice.forget _ →
      g ≫ q = P₀ ◁ altSlice.forget _ ≫ u → Pσ σ' g → Pσ σ (P₀ ◁ e ≫ g))
    (L' : L.Subcomplex) (G₀ : (P₀ ⊗ arrowsFrom F) ⊗ (L' : SSet.{u}) ⟶ X)
    (hG₀ : G₀ ≫ q = fst _ _ ≫ P₀ ◁ arrowsFrom.π F ≫ u)
    (hG₀m : lift (SSet.const m) (𝟙 (arrowsFrom F)) ▷ _ ≫ G₀ =
      fst _ _ ≫ arrowsFrom.π F ≫ B)
    (hcompat : ∀ σ, (P₀ ⊗ cells F σ) ◁ L'.ι ≫ uncurry (h σ ≫ Subcomplex.ι _) =
      (P₀ ◁ cellArrows F σ) ▷ _ ≫ G₀)
    (hlast : ∀ σ (n : ℕ) (x : L _⦋n⦌), x ∉ L'.obj _ → IsStronglyFinal
      ((h σ).app _ (L.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ (Fin.last n)).op x))) :
    ∃ H : (P₀ ⊗ arrowsFrom F) ⊗ L ⟶ X, H ≫ q = fst _ _ ≫ P₀ ◁ arrowsFrom.π F ≫ u ∧
      lift (SSet.const m) (𝟙 (arrowsFrom F)) ▷ L ≫ H = fst _ _ ≫ arrowsFrom.π F ≫ B ∧
      (P₀ ⊗ arrowsFrom F) ◁ L'.ι ≫ H = G₀ ∧
      ∀ σ, (P₀ ◁ cellArrows F σ) ▷ L ≫ H = uncurry (h σ ≫ Subcomplex.ι _) := by
  obtain ⟨H₀, hH₀q, hL, hm⟩ := exists_pointed_family hB L' G₀ hG₀ hG₀m
  let G : ∀ σ : (Δ[0] : SSet.{u}) ⟶ C, (P₀ ⊗ L) ⊗ cells F σ ⟶ X := fun σ =>
    exchange P₀ L _ ≫ uncurry (h σ ≫ Subcomplex.ι _)
  have hGq : ∀ σ, G σ ≫ q = (P₀ ⊗ L) ◁ altSlice.forget _ ≫ exchange P₀ L D ≫ fst _ _ ≫ u :=
    fun σ => by
      rw [Category.assoc, uncurry_natural_left, Category.assoc, uncurry_relativeSections_comp,
        whiskerLeft_fst_assoc]
      refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun _ => ?_
      rfl
  have hG'' : ∀ σ, (pointedParams m L').ι ▷ _ ≫ G σ =
      (pointedParams m L' : SSet.{u}) ◁ cellArrows F σ ≫ H₀ := fun σ => by
    refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun ⟨⟨⟨p, l⟩, hx⟩, c⟩ => ?_
    refine Eq.trans ?_ (show H₀.app d (⟨(p, l), hx⟩, (cellArrows F σ).app d c) = _ from rfl)
    obtain hl | hp := (Subcomplex.mem_unionProd_iff _ _ _).1 hx
    · refine Eq.trans ?_ (hL d p ⟨l, hl⟩ _ hx).symm
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app (hcompat σ) d)
        (((p, c), ⟨l, hl⟩) : ((P₀ ⊗ cells F σ) ⊗ (L' : SSet.{u})).obj d) :)
    · obtain rfl : p = (SSet.const m : L ⟶ P₀).app d l := const_app_eq hp l
      refine Eq.trans ?_ (hm d l _ hx).symm
      refine (ConcreteCategory.congr_hom (NatTrans.congr_app
        (whiskerRight_uncurry_relativeSections (q := q)
          (v := P₀ ◁ altSlice.forget (σ ≫ F) ≫ u) (P := Pσ σ)
          (m := lift (SSet.const m) (𝟙 (cells F σ))) (B := altSlice.forget (σ ≫ F) ≫ B)) d)
        ((c, (h σ).app d l) : (cells F σ ⊗ _).obj d) :).trans ?_
      exact congrArg (B.app d)
        (ConcreteCategory.congr_hom (NatTrans.congr_app (cellArrows_π σ) d) c :).symm
  obtain ⟨H', hH'q, hH'₀, hH'σ⟩ := exists_family_on_arrows hH₀q hGq hG''
    (hasFills_of_isStronglyFinal Pσ h htr L' H₀ hm hlast)
  refine ⟨exchange P₀ _ L ≫ H', ?_, ?_, ?_, fun σ => ?_⟩
  · rw [Category.assoc, hH'q]
    refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun _ => ?_
    rfl
  · refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun ⟨a, l⟩ => ?_
    have hx : ((SSet.const m : L ⟶ P₀).app d l, l) ∈ (pointedParams m L').obj d :=
      (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr (const_app_mem d l))
    refine Eq.trans ?_ (hm d l a hx)
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app hH'₀ d)
      ((⟨_, hx⟩, a) : ((pointedParams m L' : SSet.{u}) ⊗ arrowsFrom F).obj d) :)
  · refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun ⟨⟨p, a⟩, l⟩ => ?_
    have hx : (p, l.1) ∈ (pointedParams m L').obj d :=
      (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl l.2)
    refine Eq.trans ?_ (hL d p l a hx)
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app hH'₀ d)
      ((⟨(p, l.1), hx⟩, a) : ((pointedParams m L' : SSet.{u}) ⊗ arrowsFrom F).obj d) :)
  · refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun ⟨⟨p, c⟩, l⟩ => ?_
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app (hH'σ σ) d)
      (((p, l), c) : ((P₀ ⊗ L) ⊗ cells F σ).obj d) :)

/-- **A strongly final family on all arrows from strongly final ones on the slices**: families on
all arrows that restrict to the given finals are in the class, and restrictions keep classes. -/
theorem exists_final_arrows [Quasicategory D] [Quasicategory S] [InnerFibration q]
    (hB : B ≫ q = lift (SSet.const m) (𝟙 D) ≫ u)
    (htr : ∀ σ σ' (e : cells F σ ⟶ cells F σ') g, e ≫ altSlice.forget _ = altSlice.forget _ →
      g ≫ q = P₀ ◁ altSlice.forget _ ≫ u → Pσ σ' g → Pσ σ (P₀ ◁ e ≫ g))
    {PJ : (P₀ ⊗ arrowsFrom F ⟶ X) → Prop}
    (hdown : ∀ σ g, g ≫ q = P₀ ◁ arrowsFrom.π F ≫ u → PJ g →
      Pσ σ (P₀ ◁ cellArrows F σ ≫ g))
    (z : ∀ σ, (classSections u q m B (altSlice.forget (σ ≫ F)) (Pσ σ) : SSet.{u}) _⦋0⦌)
    (hz : ∀ σ, IsStronglyFinal (z σ))
    (hup : ∀ g, g ≫ q = P₀ ◁ arrowsFrom.π F ≫ u →
      lift (SSet.const m) (𝟙 (arrowsFrom F)) ≫ g = arrowsFrom.π F ≫ B →
      (∀ σ, P₀ ◁ cellArrows F σ ≫ g = lift (𝟙 _) (SSet.const (z σ)) ≫ uncurry (Subcomplex.ι _)) →
      PJ g) :
    ∃ y : (classSections u q m B (arrowsFrom.π F) PJ : SSet.{u}) _⦋0⦌, IsStronglyFinal y ∧
      ∀ σ, P₀ ◁ cellArrows F σ ≫ lift (𝟙 _) (SSet.const y) ≫ uncurry (Subcomplex.ι _) =
        lift (𝟙 _) (SSet.const (z σ)) ≫ uncurry (Subcomplex.ι _) := by
  let Y := classSections u q m B (arrowsFrom.π F) PJ
  let G₀ : (P₀ ⊗ arrowsFrom F) ⊗ ((⊥ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u}) ⟶ X :=
    { app := fun _ => ↾fun x => False.elim x.2.2
      naturality := fun _ _ _ => ConcreteCategory.hom_ext _ _ fun x => False.elim x.2.2 }
  obtain ⟨H, hHq, hHm, -, hHσ⟩ := exists_arrows_family (Pσ := Pσ)
    (fun σ => SSet.yonedaEquiv.symm (z σ)) hB htr ⊥ G₀
    (SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun x => False.elim x.2.2)
    (SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun x => False.elim x.2.2)
    (fun σ => SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun x => False.elim x.2.2)
    (fun σ n x _ => by
      refine Eq.mpr (congrArg IsStronglyFinal ?_) (hz σ)
      refine Eq.trans ?_ (SSet.yonedaEquiv.apply_symm_apply (z σ))
      exact congrArg ((SSet.yonedaEquiv.symm (z σ)).app _)
        (SSet.stdSimplex.ext _ _ fun _ => Subsingleton.elim (α := Fin 1) _ _))
  let pt : (Δ[0] : SSet.{u}) _⦋0⦌ := SSet.stdSimplex.obj₀Equiv.symm 0
  let g := lift (𝟙 _) (SSet.const pt) ≫ H
  have hgq : g ≫ q = P₀ ◁ arrowsFrom.π F ≫ u := by
    rw [Category.assoc, hHq, lift_fst_assoc, Category.id_comp]
  have hgm : lift (SSet.const m) (𝟙 (arrowsFrom F)) ≫ g = arrowsFrom.π F ≫ B := by
    refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun a => ?_
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app hHm d)
      ((a, (SSet.const pt : P₀ ⊗ arrowsFrom F ⟶ Δ[0]).app d
        ((lift (SSet.const m) (𝟙 _) : arrowsFrom F ⟶ _).app d a)) :
          (arrowsFrom F ⊗ (Δ[0] : SSet.{u})).obj d) :)
  have hgσ : ∀ σ, P₀ ◁ cellArrows F σ ≫ g =
      lift (𝟙 _) (SSet.const (z σ)) ≫ uncurry (Subcomplex.ι _) := fun σ => by
    have e : lift (𝟙 _) (SSet.const pt) ≫ (P₀ ◁ cellArrows F σ) ▷ _ ≫ H =
        lift (𝟙 _) (SSet.const pt) ≫ uncurry (SSet.yonedaEquiv.symm (z σ) ≫ Subcomplex.ι _) :=
      congrArg (_ ≫ ·) (hHσ σ)
    refine Eq.trans ?_ (e.trans ?_)
    · refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun _ => ?_
      rfl
    · rw [uncurry_natural_left, lift_whiskerLeft_assoc, const_comp]
      refine congrArg (fun w => lift (𝟙 _) (SSet.const w) ≫ uncurry (Subcomplex.ι _)) ?_
      refine Eq.trans ?_ (SSet.yonedaEquiv.apply_symm_apply (z σ))
      exact congrArg ((SSet.yonedaEquiv.symm (z σ)).app _)
        (SSet.stdSimplex.ext _ _ fun _ => Subsingleton.elim (α := Fin 1) _ _)
  let g' : (P₀ ⊗ arrowsFrom F) ⊗ (Δ[0] : SSet.{u}) ⟶ X := fst _ _ ≫ g
  let yMap : (Δ[0] : SSet.{u}) ⟶ (Y : SSet.{u}) := Subcomplex.lift (curry g')
    (range_curry_le_relativeSections g' (by rw [Category.assoc, hgq])
      (by rw [whiskerRight_fst_assoc, hgm]) fun t => by
        rw [lift_fst_assoc, Category.id_comp]
        exact hup g hgq hgm hgσ)
  let y : (Y : SSet.{u}) _⦋0⦌ := yMap.app _ pt
  have hy : lift (𝟙 _) (SSet.const y) ≫ uncurry Y.ι = g := by
    have e : (SSet.const pt : P₀ ⊗ arrowsFrom F ⟶ Δ[0]) ≫ yMap = SSet.const y := const_comp _ _
    rw [← e, ← lift_whiskerLeft_assoc, ← uncurry_natural_left,
      show yMap ≫ Y.ι = curry g' from Subcomplex.lift_ι _ _, uncurry_curry,
      lift_fst_assoc, Category.id_comp]
  refine ⟨y, fun k f hf => ?_, fun σ => by rw [hy, hgσ]⟩
  let j := uncurry (f ≫ Y.ι)
  have hjv : ∀ t, lift (𝟙 _) (SSet.const t) ≫ j =
      lift (𝟙 _) (SSet.const (f.app _ t)) ≫ uncurry Y.ι := fun t => by
    rw [show j = uncurry (f ≫ Y.ι) from rfl, uncurry_natural_left, lift_whiskerLeft_assoc,
      const_comp]
  have hjq : j ≫ q = fst _ _ ≫ P₀ ◁ arrowsFrom.π F ≫ u := by
    rw [show j = uncurry (f ≫ Y.ι) from rfl, uncurry_natural_left, Category.assoc,
      uncurry_relativeSections_comp, whiskerLeft_fst_assoc]
  have hjm : lift (SSet.const m) (𝟙 (arrowsFrom F)) ▷ _ ≫ j =
      fst _ _ ≫ arrowsFrom.π F ≫ B := by
    rw [show j = uncurry (f ≫ Y.ι) from rfl, uncurry_natural_left, ← whisker_exchange_assoc,
      whiskerRight_uncurry_relativeSections, whiskerLeft_fst_assoc]
  let Z := fun σ => classSections u q m B (altSlice.forget (σ ≫ F)) (Pσ σ)
  let jσ : ∀ σ, (∂Δ[k + 1] : SSet.{u}) ⟶ (Z σ : SSet.{u}) := fun σ =>
    Subcomplex.lift (curry ((P₀ ◁ cellArrows F σ) ▷ _ ≫ j))
      (range_curry_le_relativeSections _
        (by
          rw [Category.assoc, hjq, whiskerRight_fst_assoc,
            ← MonoidalCategory.whiskerLeft_comp_assoc, cellArrows_π])
        (by
          have e : lift (SSet.const m) (𝟙 (cells F σ)) ▷ (∂Δ[k + 1] : SSet.{u}) ≫
              (P₀ ◁ cellArrows F σ) ▷ _ =
                cellArrows F σ ▷ _ ≫ lift (SSet.const m) (𝟙 (arrowsFrom F)) ▷ _ := by
            refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun _ => ?_
            rfl
          rw [reassoc_of% e, hjm, whiskerRight_fst_assoc, ← Category.assoc (cellArrows F σ),
            cellArrows_π])
        fun t => by
          have e : lift (𝟙 _) (SSet.const t) ≫ (P₀ ◁ cellArrows F σ) ▷ _ ≫ j =
              P₀ ◁ cellArrows F σ ≫ lift (𝟙 _) (SSet.const (f.app _ t)) ≫ uncurry Y.ι := by
            rw [← hjv]
            refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun _ => ?_
            rfl
          rw [e]
          exact hdown σ _ (relativeSections_vertex (f.app _ t)).2
            (relativeSections_vertex (f.app _ t)).1)
  have hjσlast : ∀ σ, (jσ σ).app _ (boundaryVertex k (Fin.last (k + 1))) = z σ := fun σ => by
    refine Subtype.ext ((homVertexEquiv (P₀ ⊗ cells F σ) X).symm.injective ?_)
    refine (homVertexEquiv_symm_app_eq_lift_comp_uncurry (curry _) _).trans (Eq.trans ?_
      (homVertexEquiv_symm_app_eq_lift_comp_uncurry (Z σ).ι (z σ)).symm)
    rw [uncurry_curry, ← hgσ σ, ← hy, ← hf, ← hjv]
    refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun _ => ?_
    rfl
  choose h hh using fun σ => hz σ k (jσ σ) (hjσlast σ)
  obtain ⟨H', hH'q, hH'm, hH'j, -⟩ := exists_arrows_family (Pσ := Pσ) h hB htr ∂Δ[k + 1] j hjq hjm
    (fun σ => by
      rw [← uncurry_natural_left, reassoc_of% hh σ, Subcomplex.lift_ι, uncurry_curry])
    fun σ n x hx => by
      refine Eq.mpr (congrArg IsStronglyFinal ?_) (hz σ)
      rw [← hjσlast σ, ← hh σ]
      refine congrArg ((h σ).app _) (SSet.stdSimplex.ext _ _ fun _ => ?_)
      obtain ⟨i, hi⟩ := not_not.1 hx (Fin.last (k + 1))
      exact le_antisymm (Fin.le_last _)
        (hi.ge.trans ((stdSimplex.asOrderHom x).monotone (Fin.le_last i)))
  refine ⟨Subcomplex.lift (curry H') (range_curry_le_relativeSections H' hH'q hH'm fun t => ?_),
    ?_⟩
  · obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
    have ht : stdSimplex.obj₀Equiv.symm i ∈ (∂Δ[k + 1] : (Δ[k + 1] : SSet.{u}).Subcomplex).obj _ :=
      vertex_mem_boundary i (stdSimplex.obj₀Equiv.symm 0)
    have e : lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ H' =
        lift (𝟙 _) (SSet.const (f.app _ ⟨_, ht⟩)) ≫ uncurry Y.ι := by
      refine Eq.trans ?_ (hjv _)
      rw [← hH'j]
      refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun _ => ?_
      rfl
    rw [e]
    exact (relativeSections_vertex (f.app _ _)).1
  · rw [← cancel_mono Y.ι, Category.assoc, Subcomplex.lift_ι, ← curry_natural_left, hH'j]
    exact curry_uncurry _

end FieldTheoryResults.DefectTriple.Squares

end
