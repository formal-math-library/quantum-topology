import Canon.Bridge.Proofs.InfinityCat.LeftBaseChange.OverSliceLocality
import Canon.InfinityCat.FullSubcomplex
import Canon.Lemmas.SSet.UliftWeakEquivalence

/-!
# Base changes along maps to a nerve that lifts the slice

Let `j : nerve K ⟶ D` be a map to a quasicategory and `q` a lift of the slice of `j` over a vertex
`x` to the nerve of a category `J` with a faithful functor `F` to `K` in which a morphism over an
identity has equal ends, like the forgetful functor of an over-category. The base change of `q`
along `G : U ⥤ J` is the part of the fat slice of `G ⋙ F` over `x` at the vertices where the
lift is `G`. This part corresponds to the same part of the slice, as the homotopy equivalence of
the two slices is over `U` and such vertices are stable along edges that are constant in `U`.

## Main results

* `SSet.isContractible_baseChange_of_isContractible_sliceVertices`: contractibility passes from
  the part of the slice to the base change.
-/

universe u v w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open InfinityCat

noncomputable section

namespace SSet

/-- The vertices of an interval are its two ends. -/
private theorem interval_vertex (t : (Δ[1] : SSet.{u}) _⦋0⦌) :
    t = stdSimplex.obj₀Equiv.symm 0 ∨ t = stdSimplex.obj₀Equiv.symm 1 := by
  obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
  fin_cases i
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- A homotopy restricts to full subcomplexes that both its ends respect. -/
private theorem mk_restrict_eq {X Y : SSet.{u}} {P : Set (X _⦋0⦌)} {Q : Set (Y _⦋0⦌)}
    {f g : X ⟶ Y} (H : X ⊗ Δ[1] ⟶ Y) (h₀ : ι₀ ≫ H = f) (h₁ : ι₁ ≫ H = g)
    {f' g' : (InfinityCat.fullSubcomplex X P : SSet.{u}) ⟶ InfinityCat.fullSubcomplex Y Q}
    (hf : f' ≫ (InfinityCat.fullSubcomplex Y Q).ι = (InfinityCat.fullSubcomplex X P).ι ≫ f)
    (hg : g' ≫ (InfinityCat.fullSubcomplex Y Q).ι = (InfinityCat.fullSubcomplex X P).ι ≫ g) :
    HigherCat.HomotopyClass.mk f' = HigherCat.HomotopyClass.mk g' := by
  let i := (InfinityCat.fullSubcomplex X P).ι
  let H' : (InfinityCat.fullSubcomplex X P : SSet.{u}) ⊗ Δ[1] ⟶
      InfinityCat.fullSubcomplex Y Q :=
    Subcomplex.lift (i ▷ Δ[1] ≫ H) (by
      rintro m _ ⟨z, rfl⟩ v
      rw [← NatTrans.naturality_apply]
      obtain ⟨a, t, hat⟩ : ∃ a t, ((InfinityCat.fullSubcomplex X P : SSet.{u}) ⊗ Δ[1]).map
          v.op z = (a, t) := ⟨_, _, rfl⟩
      rw [hat]
      have hv : ∀ {k : (InfinityCat.fullSubcomplex X P : SSet.{u}) ⟶
          InfinityCat.fullSubcomplex Y Q} {k₀ : X ⟶ Y},
          k ≫ (InfinityCat.fullSubcomplex Y Q).ι = i ≫ k₀ → k₀.app (op ⦋0⦌) a.1 ∈ Q :=
        fun {k k₀} hk => by
          have ha := ConcreteCategory.congr_hom (NatTrans.congr_app hk (op ⦋0⦌)) a
          have hQ := (k.app (op ⦋0⦌) a).2 (𝟙 _)
          simp only [op_id, CategoryTheory.Functor.map_id] at hQ
          exact ha ▸ hQ
      rcases interval_vertex t with rfl | rfl
      · convert hv (hf.trans (congrArg (i ≫ ·) h₀.symm)) using 1
        rfl
      · convert hv (hg.trans (congrArg (i ≫ ·) h₁.symm)) using 1
        rfl)
  have e₀ : ι₀ ≫ H' = f' := by
    rw [← cancel_mono (InfinityCat.fullSubcomplex Y Q).ι, hf, Category.assoc]
    refine (congrArg (ι₀ ≫ ·) (Subcomplex.lift_ι _ _)).trans ?_
    rw [ι₀_comp_assoc, h₀]
  have e₁ : ι₁ ≫ H' = g' := by
    rw [← cancel_mono (InfinityCat.fullSubcomplex Y Q).ι, hg, Category.assoc]
    refine (congrArg (ι₁ ≫ ·) (Subcomplex.lift_ι _ _)).trans ?_
    rw [ι₁_comp_assoc, h₁]
  exact HigherCat.HomotopyClass.mk_eq_of_homotopy (RelativeMorphism.Homotopy.mk H' e₀ e₁
    (by ext n ⟨⟨z, hz⟩, _⟩; exact hz.elim))

/-- A map that respects the vertices restricts to the full subcomplexes. -/
private def restrictFull {X Y : SSet.{u}} {P : Set (X _⦋0⦌)} {Q : Set (Y _⦋0⦌)}
    (f : X ⟶ Y) (h : ∀ z ∈ P, f.app _ z ∈ Q) :
    (InfinityCat.fullSubcomplex X P : SSet.{u}) ⟶ InfinityCat.fullSubcomplex Y Q :=
  Subcomplex.lift ((InfinityCat.fullSubcomplex X P).ι ≫ f) (by
    rintro m _ ⟨z, rfl⟩ v
    change Y.map v.op (f.app m z.1) ∈ Q
    rw [← NatTrans.naturality_apply]
    exact h _ (z.2 v))

/-- The restriction of a map is the map on the full subcomplex. -/
private theorem restrictFull_ι {X Y : SSet.{u}} {P : Set (X _⦋0⦌)} {Q : Set (Y _⦋0⦌)}
    (f : X ⟶ Y) (h : ∀ z ∈ P, f.app _ z ∈ Q) :
    restrictFull f h ≫ (InfinityCat.fullSubcomplex Y Q).ι =
      (InfinityCat.fullSubcomplex X P).ι ≫ f :=
  Subcomplex.lift_ι _ _

/-- The composite of two restrictions is the restriction of the composite. -/
private theorem restrictFull_comp_ι {X Y Z : SSet.{u}} {P : Set (X _⦋0⦌)} {Q : Set (Y _⦋0⦌)}
    {R : Set (Z _⦋0⦌)} (f : X ⟶ Y) (g : Y ⟶ Z) (hf : ∀ z ∈ P, f.app _ z ∈ Q)
    (hg : ∀ z ∈ Q, g.app _ z ∈ R) :
    (restrictFull f hf ≫ restrictFull g hg) ≫ (InfinityCat.fullSubcomplex Z R).ι =
      (InfinityCat.fullSubcomplex X P).ι ≫ f ≫ g := by
  rw [Category.assoc, restrictFull_ι, ← Category.assoc, restrictFull_ι, Category.assoc]

/-- The base change of a composite over the base is the composite of the base changes. -/
private theorem baseChangeMapOver_comp {T V R R' R'' : SSet.{u}} (η : T ⟶ V) {ω : R ⟶ V}
    {ω' : R' ⟶ V} {ω'' : R'' ⟶ V} {f : R ⟶ R'} {g : R' ⟶ R''} (hf : f ≫ ω' = ω)
    (hg : g ≫ ω'' = ω') (h : (f ≫ g) ≫ ω'' = ω) :
    baseChangeMapOver η f hf ≫ baseChangeMapOver η g hg = baseChangeMapOver η (f ≫ g) h := by
  ext m z
  rfl

/-- The base change of the identity is the identity. -/
private theorem baseChangeMapOver_id {T V R : SSet.{u}} (η : T ⟶ V) (ω : R ⟶ V)
    (h : 𝟙 R ≫ ω = ω) : baseChangeMapOver η (𝟙 R) h = 𝟙 _ := by
  ext m z
  rfl

/-- A base-changed homotopy is constant in the source of the base change. -/
private theorem baseChangeHomotopy_ι_fst {T V R R' : SSet.{u}} (η : T ⟶ V) {ω : R ⟶ V}
    {ω' : R' ⟶ V} (H : R ⊗ Δ[1] ⟶ R') (h : H ≫ ω' = fst R _ ≫ ω) :
    baseChangeHomotopy η H h ≫ (baseChange.complex ω' η).ι ≫ fst T R' =
      fst _ _ ≫ (baseChange.complex ω η).ι ≫ fst T R := by
  rw [baseChangeHomotopy, ← Category.assoc]
  refine (congrArg (· ≫ fst T R') (Subcomplex.lift_ι _ _)).trans ?_
  rw [lift_fst]

/-- Simplices of a nerve with equal vertices and equal images under a faithful functor are
equal. -/
private theorem nerve_ext_faithful {J K : Type (max v w)} [Category.{v} J] [Category.{v} K]
    (F : J ⥤ K) [F.Faithful] {m : SimplexCategoryᵒᵖ} {a b : (nerve J).obj m}
    (h : (nerveMap F).app m a = (nerveMap F).app m b)
    (h₀ : ∀ v : ⦋0⦌ ⟶ m.unop, (nerve J).map v.op a = (nerve J).map v.op b) : a = b := by
  have ho : ∀ i, a.obj i = b.obj i := fun i =>
    congrArg (fun c : ComposableArrows J 0 => c.obj 0)
      (h₀ (SimplexCategory.const ⦋0⦌ m.unop i))
  refine CategoryTheory.Functor.ext ho fun i i' f => F.map_injective ?_
  have h' : (a : ComposableArrows J m.unop.len) ⋙ F = (b : ComposableArrows J m.unop.len) ⋙ F := h
  have e := CategoryTheory.Functor.congr_hom h' f
  simp only [CategoryTheory.Functor.map_comp, eqToHom_map]
  exact e

/-- A degenerate edge of a nerve is an identity. -/
private theorem nerve_σ_map {C : Type (max v w)} [Category.{v} C] (c : (nerve C) _⦋0⦌)
    {i i' : Fin 2} (f : i ⟶ i') :
    ∃ h, (show ComposableArrows C 1 from (nerve C).σ 0 c).map f = eqToHom h := by
  have hi : (SimplexCategory.σ (n := 0) 0).toOrderHom i =
      (SimplexCategory.σ (n := 0) 0).toOrderHom i' := Subsingleton.elim (α := Fin 1) _ _
  let c' : ComposableArrows C 0 := c
  refine ⟨congrArg c'.obj hi, ?_⟩
  exact (congrArg c'.map (Subsingleton.elim _ (eqToHom hi))).trans (eqToHom_map c' hi)

variable {D : SSet.{max v w}} (x : D _⦋0⦌)
  {K J U : Type (max v w)} [Category.{v} K] [Category.{v} J] [Category.{v} U]
  (j : nerve K ⟶ D) (F : J ⥤ K) (G : U ⥤ J)

/-- The fat slice of `j` over `x`. -/
private abbrev fatSlice : (nerve K ⊗ altSliceOver (yonedaEquiv.symm x)).Subcomplex :=
  baseChange.complex (altSliceOver.forget (yonedaEquiv.symm x)) j

/-- The slice of `G ⋙ F` over `x`. -/
private abbrev slimIndex : (nerve U ⊗ overVertex x).Subcomplex :=
  baseChange.complex (overVertex.forget x) (nerveMap (G ⋙ F) ≫ j)

/-- The fat slice of `G ⋙ F` over `x`. -/
private abbrev fatIndex : (nerve U ⊗ altSliceOver (yonedaEquiv.symm x)).Subcomplex :=
  baseChange.complex (altSliceOver.forget (yonedaEquiv.symm x)) (nerveMap (G ⋙ F) ≫ j)

/-- The fat slice of `G ⋙ F` maps to that of `j`. -/
private abbrev fatIndexMap : (fatIndex x j F G : SSet.{max v w}) ⟶ fatSlice x j :=
  baseChange.map (altSliceOver.forget (yonedaEquiv.symm x)) (nerveMap (G ⋙ F)) rfl

/-- The slice of `G ⋙ F` maps to the fat slice of `j`. -/
def toFatSlice :
    (baseChange.complex (overVertex.forget x) (nerveMap (G ⋙ F) ≫ j) : SSet.{max v w}) ⟶
      baseChange.complex (altSliceOver.forget (yonedaEquiv.symm x)) j :=
  baseChangeMapOver _ (altSliceOver.ofSlim x) (altSliceOver.ofSlim_forget x) ≫ fatIndexMap x j F G

variable (q : (baseChange.complex (altSliceOver.forget (yonedaEquiv.symm x)) j : SSet.{max v w}) ⟶
  nerve J)

/-- The vertices of the slice of `G ⋙ F` at which the lift is `G`. -/
def sliceVertices :
    Set ((baseChange.complex (overVertex.forget x) (nerveMap (G ⋙ F) ≫ j) :
      SSet.{max v w}) _⦋0⦌) :=
  {z | q.app _ ((toFatSlice x j F G).app _ z) = (nerveMap G).app _ z.1.1}

/-- The vertices of the fat slice of `G ⋙ F` at which the lift is `G`. -/
private abbrev fatVertices : Set ((fatIndex x j F G : SSet.{max v w}) _⦋0⦌) :=
  {z | q.app _ ((fatIndexMap x j F G).app _ z) = (nerveMap G).app _ z.1.1}

/-- A vertex of the slice is one at which the lift is `G` when its comparison is one. -/
private theorem mem_sliceVertices_iff
    (z : (baseChange.complex (overVertex.forget x) (nerveMap (G ⋙ F) ≫ j) :
      SSet.{max v w}) _⦋0⦌) :
    z ∈ sliceVertices x j F G q ↔
      (baseChangeMapOver (nerveMap (G ⋙ F) ≫ j) (altSliceOver.ofSlim x)
        (altSliceOver.ofSlim_forget x)).app _ z ∈ fatVertices x j F G q :=
  Iff.rfl

variable {F} in
/-- Whether the lift is `G` does not change along an edge that is constant in `U`. -/
private theorem mem_fatVertices_iff_of_edge
    (hq : q ≫ nerveMap F = (fatSlice x j).ι ≫ fst _ _)
    (hF : ∀ {a b : J} (f : a ⟶ b) (h : F.obj a = F.obj b), F.map f = eqToHom h → a = b)
    (e : (fatIndex x j F G : SSet.{max v w}) _⦋1⦌) (u : (nerve U) _⦋0⦌)
    (he : e.1.1 = (nerve U).σ 0 u) :
    (fatIndex x j F G : SSet.{max v w}).δ 1 e ∈ fatVertices x j F G q ↔
      (fatIndex x j F G : SSet.{max v w}).δ 0 e ∈ fatVertices x j F G q := by
  have hu : ∀ i : Fin 2, ((fatIndex x j F G : SSet.{max v w}).δ i e).1.1 = u := fun i => by
    refine (congrArg ((nerve U).δ i) he).trans ?_
    fin_cases i
    · exact SSet.δ_comp_σ_self_apply (S := nerve U) 0 u
    · exact SSet.δ_comp_σ_succ_apply (S := nerve U) 0 u
  let y : ComposableArrows J 1 := q.app _ ((fatIndexMap x j F G).app _ e)
  have hy : (nerveMap F).app (op ⦋1⦌) y =
      (nerveMap (G ⋙ F)).app (op ⦋1⦌) ((nerve U).σ 0 u) :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app hq _) _).trans
      (congrArg ((nerveMap (G ⋙ F)).app (op ⦋1⦌)) he)
  have hends : y.obj 0 = y.obj 1 := by
    have hy' : y ⋙ F = (show ComposableArrows K 1 from
        (nerve K).σ 0 ((nerveMap (G ⋙ F)).app (op ⦋0⦌) u)) :=
      hy.trans (σ_naturality_apply (nerveMap (G ⋙ F)) 0 u)
    have h' := CategoryTheory.Functor.congr_hom hy'
      (homOfLE (show (0 : Fin 2) ≤ 1 by decide))
    obtain ⟨e₁, he₁⟩ := nerve_σ_map.{v, w} ((nerveMap (G ⋙ F)).app (op ⦋0⦌) u)
      (homOfLE (show (0 : Fin 2) ≤ 1 by decide))
    refine hF (y.map (homOfLE (show (0 : Fin 2) ≤ 1 by decide)))
      ((CategoryTheory.Functor.congr_obj hy' 0).trans
        (e₁.trans (CategoryTheory.Functor.congr_obj hy' 1).symm)) (h'.trans ?_)
    rw [he₁, eqToHom_trans, eqToHom_trans]
  have key : q.app _ ((fatIndexMap x j F G).app _ ((fatIndex x j F G : SSet.{max v w}).δ 1 e)) =
      q.app _ ((fatIndexMap x j F G).app _ ((fatIndex x j F G : SSet.{max v w}).δ 0 e)) := by
    rw [δ_naturality_apply, δ_naturality_apply, δ_naturality_apply, δ_naturality_apply]
    exact ComposableArrows.ext₀ hends
  show _ = _ ↔ _ = _
  rw [key, hu 1, hu 0]

variable {F} in
/-- A homotopy over `U` does not change whether the lift is `G`. -/
private theorem mem_fatVertices_iff_of_homotopy {X : SSet.{max v w}}
    (hq : q ≫ nerveMap F = (fatSlice x j).ι ≫ fst _ _)
    (hF : ∀ {a b : J} (f : a ⟶ b) (h : F.obj a = F.obj b), F.map f = eqToHom h → a = b)
    (H : X ⊗ Δ[1] ⟶ fatIndex x j F G) (π : X ⟶ nerve U)
    (hH : H ≫ (fatIndex x j F G).ι ≫ fst _ _ = fst _ _ ≫ π) {f g : X ⟶ fatIndex x j F G}
    (h₀ : ι₀ ≫ H = f) (h₁ : ι₁ ≫ H = g) (z : X _⦋0⦌) :
    f.app _ z ∈ fatVertices x j F G q ↔ g.app _ z ∈ fatVertices x j F G q := by
  subst h₀ h₁
  let e : (X ⊗ Δ[1]) _⦋1⦌ := (X.σ 0 z, yonedaEquiv (𝟙 (Δ[1] : SSet.{max v w})))
  have hH' := ConcreteCategory.congr_hom (NatTrans.congr_app hH (op ⦋1⦌)) e
  have he : (H.app (op ⦋1⦌) e).1.1 = (nerve U).σ 0 (π.app _ z) :=
    hH'.trans (σ_naturality_apply π 0 z)
  have h := mem_fatVertices_iff_of_edge.{v, w} x j G q hq hF (H.app _ e) _ he
  rw [← δ_naturality_apply, ← δ_naturality_apply] at h
  have E₁ : (ι₀ : X ⟶ X ⊗ Δ[1]).app _ z = (X ⊗ Δ[1]).δ 1 e :=
    Prod.ext (SSet.δ_comp_σ_succ_apply (S := X) 0 z).symm (stdSimplex.obj₀Equiv.injective rfl)
  have E₀ : (ι₁ : X ⟶ X ⊗ Δ[1]).app _ z = (X ⊗ Δ[1]).δ 0 e :=
    Prod.ext (SSet.δ_comp_σ_self_apply (S := X) 0 z).symm (stdSimplex.obj₀Equiv.injective rfl)
  show H.app _ ((ι₀ : X ⟶ X ⊗ Δ[1]).app _ z) ∈ _ ↔ H.app _ ((ι₁ : X ⟶ X ⊗ Δ[1]).app _ z) ∈ _
  rw [E₁, E₀]
  exact h

variable {F} in
/-- A homotopy over `D` into the fat slice, after base change, does not change whether the lift
is `G`. -/
private theorem mem_fatVertices_iff_of_baseChangeHomotopy {R : SSet.{max v w}} {ω : R ⟶ D}
    (hq : q ≫ nerveMap F = (fatSlice x j).ι ≫ fst _ _)
    (hF : ∀ {a b : J} (f : a ⟶ b) (h : F.obj a = F.obj b), F.map f = eqToHom h → a = b)
    (H : R ⊗ Δ[1] ⟶ altSliceOver (yonedaEquiv.symm x))
    (hH : H ≫ altSliceOver.forget (yonedaEquiv.symm x) = fst R _ ≫ ω)
    {f g : R ⟶ altSliceOver (yonedaEquiv.symm x)} (h₀ : ι₀ ≫ H = f) (h₁ : ι₁ ≫ H = g)
    (hf : f ≫ altSliceOver.forget (yonedaEquiv.symm x) = ω)
    (hg : g ≫ altSliceOver.forget (yonedaEquiv.symm x) = ω)
    (z : (baseChange.complex ω (nerveMap (G ⋙ F) ≫ j) : SSet.{max v w}) _⦋0⦌) :
    (baseChangeMapOver (nerveMap (G ⋙ F) ≫ j) f hf).app _ z ∈ fatVertices x j F G q ↔
      (baseChangeMapOver (nerveMap (G ⋙ F) ≫ j) g hg).app _ z ∈ fatVertices x j F G q :=
  have e := ι_baseChangeHomotopy (nerveMap (G ⋙ F) ≫ j) H hH h₀ h₁ hf hg
  mem_fatVertices_iff_of_homotopy.{v, w} x j G q hq hF _
    ((baseChange.complex ω (nerveMap (G ⋙ F) ≫ j)).ι ≫ fst _ _)
    (baseChangeHomotopy_ι_fst _ H hH) e.1 e.2 z

variable {F} in
/-- The slices of `G ⋙ F` are equivalent at the vertices where the lift is `G`. -/
private theorem isWeakEquivalence_restrictFull_ofSlim [Quasicategory D]
    (hq : q ≫ nerveMap F = (fatSlice x j).ι ≫ fst _ _)
    (hF : ∀ {a b : J} (f : a ⟶ b) (h : F.obj a = F.obj b), F.map f = eqToHom h → a = b)
    (h : ∀ z ∈ sliceVertices x j F G q,
      (baseChangeMapOver (nerveMap (G ⋙ F) ≫ j) (altSliceOver.ofSlim x)
        (altSliceOver.ofSlim_forget x)).app _ z ∈ fatVertices x j F G q) :
    HigherCat.IsWeakEquivalence (restrictFull _ h) := by
  obtain ⟨ψ, d, hψ, ⟨H₀, a₀, a₁, a₂⟩, ⟨H₁, b₀, b₁, b₂⟩, ⟨H₂, c₀, c₁, c₂⟩⟩ :=
    altSliceOver.exists_inverse_ofSlim x
  have hd : d ≫ altSliceOver.forget _ = altSliceOver.forget (yonedaEquiv.symm x) := by
    rw [← c₁, Category.assoc, c₂, ι₁_fst_assoc, Category.id_comp]
  have hsψ : (altSliceOver.ofSlim x ≫ ψ) ≫ overVertex.forget x = overVertex.forget x := by
    rw [Category.assoc, hψ, altSliceOver.ofSlim_forget]
  have hψs : (ψ ≫ altSliceOver.ofSlim x) ≫ altSliceOver.forget _ =
      altSliceOver.forget (yonedaEquiv.symm x) := by
    rw [Category.assoc, altSliceOver.ofSlim_forget, hψ]
  rw [hsψ] at a₂
  rw [hψs] at b₂
  rw [Category.id_comp] at c₂
  let η := nerveMap (G ⋙ F) ≫ j
  obtain ⟨A₀, A₁⟩ := ι_baseChangeHomotopy η H₀ a₂ a₀ a₁ hsψ (Category.id_comp _)
  obtain ⟨B₀, B₁⟩ := ι_baseChangeHomotopy η H₁ b₂ b₀ b₁ hψs hd
  obtain ⟨C₀, C₁⟩ := ι_baseChangeHomotopy η H₂ c₂ c₀ c₁ (Category.id_comp _) hd
  have hd' : ∀ z ∈ fatVertices x j F G q,
      (baseChangeMapOver η d hd).app _ z ∈ fatVertices x j F G q := fun z hz => by
    have h' := (mem_fatVertices_iff_of_baseChangeHomotopy.{v, w} x j G q hq hF H₂ c₂ c₀ c₁
      (Category.id_comp _) hd z).1
    rw [baseChangeMapOver_id] at h'
    exact h' hz
  have hψ' : ∀ z ∈ fatVertices x j F G q,
      (baseChangeMapOver η ψ hψ).app _ z ∈ sliceVertices x j F G q := fun z hz => by
    have h' := (mem_fatVertices_iff_of_baseChangeHomotopy.{v, w} x j G q hq hF H₁ b₂ b₀ b₁
      hψs hd z).2 (hd' z hz)
    rw [← baseChangeMapOver_comp η hψ (altSliceOver.ofSlim_forget x) hψs] at h'
    exact (mem_sliceVertices_iff.{v, w} x j F G q _).2 h'
  refine HigherCat.isWeakEquivalence_of_homotopyInverse _ (restrictFull _ hψ') ?_ ?_
  · exact mk_restrict_eq (baseChangeHomotopy η H₀ a₂) A₀ A₁
      ((restrictFull_comp_ι _ _ _ _).trans (congrArg (_ ≫ ·)
        (baseChangeMapOver_comp η (altSliceOver.ofSlim_forget x) hψ hsψ)))
      ((Category.id_comp _).trans ((Category.comp_id _).symm.trans
        (congrArg (_ ≫ ·) (baseChangeMapOver_id η _ (Category.id_comp _)).symm)))
  · exact (mk_restrict_eq (baseChangeHomotopy η H₁ b₂) B₀ B₁
      (g' := restrictFull _ hd')
      ((restrictFull_comp_ι _ _ _ _).trans (congrArg (_ ≫ ·)
        (baseChangeMapOver_comp η hψ (altSliceOver.ofSlim_forget x) hψs)))
      (restrictFull_ι _ _)).trans
      (mk_restrict_eq (baseChangeHomotopy η H₂ c₂) C₀ C₁
        ((Category.id_comp _).trans ((Category.comp_id _).symm.trans
          (congrArg (_ ≫ ·) (baseChangeMapOver_id η _ (Category.id_comp _)).symm)))
        (restrictFull_ι _ _)).symm

variable {F} in
/-- **Contractibility passes from the part of the slice at the vertices where the lift is `G` to
the base change along `G`.** -/
theorem isContractible_baseChange_of_isContractible_sliceVertices [Quasicategory D] [F.Faithful]
    (hq : q ≫ nerveMap F =
      (baseChange.complex (altSliceOver.forget (yonedaEquiv.symm x)) j).ι ≫ fst _ _)
    (hF : ∀ {a b : J} (f : a ⟶ b) (h : F.obj a = F.obj b), F.map f = eqToHom h → a = b)
    (h : IsContractible (InfinityCat.fullSubcomplex _ (sliceVertices x j F G q) : SSet.{max v w})) :
    IsContractible (baseChange.complex (nerveMap G) q : SSet.{max v w}) := by
  let C := baseChange.complex (nerveMap G) q
  let Z := fatIndex x j F G
  let Vf := InfinityCat.fullSubcomplex (Z : SSet.{max v w}) (fatVertices x j F G q)
  let χ := fatIndexMap x j F G
  -- a simplex of the base change is a simplex of the fat slice of `G ⋙ F`
  have hC : ∀ {m : SimplexCategoryᵒᵖ} (c : C.obj m),
      (nerveMap (G ⋙ F)).app m c.1.2 = c.1.1.1.1 := fun {m} c =>
    ((congrArg ((nerveMap F).app m) c.2).symm.trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app hq m) c.1.1))
  let a₀ : (C : SSet.{max v w}) ⟶ Z :=
    Subcomplex.lift (lift (C.ι ≫ snd _ _) (C.ι ≫ fst _ _ ≫ (fatSlice x j).ι ≫ snd _ _)) (by
      rintro m _ ⟨c, rfl⟩
      exact (congrArg (j.app m) (hC c)).trans c.1.1.2)
  have ha : ∀ {m : SimplexCategoryᵒᵖ} (c : C.obj m),
      χ.app m (a₀.app m c) = c.1.1 := fun c => Subtype.ext (Prod.ext (hC c) rfl)
  let a : (C : SSet.{max v w}) ⟶ Vf := Subcomplex.lift a₀ (by
    rintro m _ ⟨c, rfl⟩ v
    rw [← NatTrans.naturality_apply]
    exact (congrArg (q.app _) (ha _)).trans ((C : SSet.{max v w}).map v.op c).2)
  have hb : ∀ {m : SimplexCategoryᵒᵖ} (z : Vf.obj m),
      q.app m (χ.app m z.1) = (nerveMap G).app m z.1.1.1 := fun {m} z => by
    refine nerve_ext_faithful.{v, w} F
      (ConcreteCategory.congr_hom (NatTrans.congr_app hq m) _) fun v => ?_
    rw [← NatTrans.naturality_apply, ← NatTrans.naturality_apply, ← NatTrans.naturality_apply]
    exact z.2 v
  let b : (Vf : SSet.{max v w}) ⟶ C :=
    Subcomplex.lift (lift (Vf.ι ≫ χ) (Vf.ι ≫ Z.ι ≫ fst _ _)) (by
      rintro m _ ⟨z, rfl⟩
      exact hb z)
  have hba : b ≫ a = 𝟙 _ := by
    ext m z
    rfl
  have hab : a ≫ b = 𝟙 _ := by
    ext m c
    exact Subtype.ext (Prod.ext (ha c) rfl)
  have hs : ∀ z ∈ sliceVertices x j F G q,
      (baseChangeMapOver (nerveMap (G ⋙ F) ≫ j) (altSliceOver.ofSlim x)
        (altSliceOver.ofSlim_forget x)).app _ z ∈ fatVertices x j F G q := fun _ hz => hz
  have h₁ := (Ulift.isWeakEquivalence_iff_higherCat _).1 h
  have h₂ : HigherCat.IsWeakEquivalence (restrictFull _ hs ≫ b) :=
    (isWeakEquivalence_restrictFull_ofSlim.{v, w} x j G q hq hF hs).comp
      (HigherCat.isWeakEquivalence_of_homotopyInverse b a (congrArg _ hba) (congrArg _ hab))
  refine (Ulift.isWeakEquivalence_iff_higherCat _).2 (h₂.of_comp_left ?_)
  rw [stdSimplex.isTerminalObj₀.hom_ext
    ((restrictFull _ hs ≫ b) ≫ stdSimplex.isTerminalObj₀.from _)
    (stdSimplex.isTerminalObj₀.from _)]
  exact h₁

end SSet

end
