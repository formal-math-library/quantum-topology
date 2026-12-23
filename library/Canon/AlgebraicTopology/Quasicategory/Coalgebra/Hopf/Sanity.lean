import Canon.AlgebraicGeometry.Spectral.AffineLine.Sanity
import Canon.AlgebraicTopology.Quasicategory.Coalgebra.Hopf

/-!
# Tests of Hopf algebra objects

* The choices in the definition are harmless: `IsFirstFactor.unique`,
  `IsCogroupSection.existsUnique`.
* Commutative monoids are the commutative coalgebras of the opposite of the category of types, with
  its coproduct; such a monoid is a cogroup exactly when it is a group:
  `isCogroupSection_monoidSection_iff`. So the comultiplication matters: on a set of two elements,
  addition modulo two gives a cogroup and multiplication does not.
* The bialgebra object of the terminal symmetric monoidal ∞-category is a Hopf algebra:
  `isHopfAlgebra_terminalBialgebra`.
-/

noncomputable section

universe v u

open CategoryTheory Opposite MonoidalCategory Simplicial

theorem FinBasedSet.first_fold : FinBasedSet.first ≫ FinBasedSet.fold 2 = 𝟙 _ :=
  InducedCategory.hom_ext (ObjectProperty.hom_ext _ (Pointed.Hom.ext (funext fun x => by
    rcases x with _ | x
    · rfl
    · exact congrArg some (Subsingleton.elim (α := Fin 1) _ _))))

namespace CategoryTheory

/-! ### The choices are harmless -/

section Choices

variable {𝒳 : Type u} [Category.{v} 𝒳] {F : 𝒳 ⥤ FinBasedSet.Skelᵒᵖ} {σ : FinBasedSet.Skelᵒᵖ ⥤ 𝒳}

/-- There is only one inclusion of the first factor, if a map from `(H, 𝟙)` to `(H, H)` is
determined by its first component (the unit `𝟙` is initial). -/
theorem IsFirstFactor.unique
    (hU : ∀ (Y : 𝒳) (v v' : Y ⟶ σ.obj (op (2 : ℕ))),
      F.IsHomLift (𝟙 (op (2 : ℕ) : FinBasedSet.Skelᵒᵖ)) v →
      F.IsHomLift (𝟙 (op (2 : ℕ) : FinBasedSet.Skelᵒᵖ)) v' →
      F.IsStronglyCartesian FinBasedSet.first.op (v ≫ σ.map FinBasedSet.first.op) →
      v ≫ σ.map FinBasedSet.first.op = v' ≫ σ.map FinBasedSet.first.op → v = v')
    {j j' : σ.obj (op (1 : ℕ)) ⟶ σ.obj (op (2 : ℕ))} (hj : IsFirstFactor F σ j)
    (hj' : IsFirstFactor F σ j') : j = j' := by
  obtain ⟨Y, c, v, hc, hv, hy, h1, rfl⟩ := hj
  obtain ⟨Y', c', v', hc', hv', hy', h1', rfl⟩ := hj'
  let θ : Y ⟶ Y' := Functor.IsStronglyCartesian.map F FinBasedSet.first.op
    (v' ≫ σ.map FinBasedSet.first.op) (Category.id_comp FinBasedSet.first.op).symm
    (v ≫ σ.map FinBasedSet.first.op)
  have hθ : θ ≫ v' ≫ σ.map FinBasedSet.first.op = v ≫ σ.map FinBasedSet.first.op :=
    Functor.IsStronglyCartesian.fac F FinBasedSet.first.op _ _ _
  have hθ' : F.IsHomLift (𝟙 (op (2 : ℕ) : FinBasedSet.Skelᵒᵖ)) θ :=
    Functor.IsStronglyCartesian.map_isHomLift F FinBasedSet.first.op _ _ _
  have e1 : v = θ ≫ v' := hU _ _ _ hv inferInstance hy (by rw [Category.assoc, hθ])
  have e2 : c ≫ θ = c' := by
    have : F.IsHomLift (FinBasedSet.fold 2).op (c ≫ θ) := inferInstance
    refine Functor.IsStronglyCartesian.ext F FinBasedSet.first.op (v' ≫ σ.map FinBasedSet.first.op)
      (FinBasedSet.fold 2).op ?_
    rw [Category.assoc, hθ, h1, h1']
  rw [e1, ← e2, Category.assoc]

/-- The universal property holds for every choice of `H ⊗ H` and of the maps. -/
theorem IsCogroupSection.existsUnique (h : IsCogroupSection F σ)
    (hU : ∀ (Y : 𝒳) (v v' : Y ⟶ σ.obj (op (2 : ℕ))),
      F.IsHomLift (𝟙 (op (2 : ℕ) : FinBasedSet.Skelᵒᵖ)) v →
      F.IsHomLift (𝟙 (op (2 : ℕ) : FinBasedSet.Skelᵒᵖ)) v' →
      F.IsStronglyCartesian FinBasedSet.first.op (v ≫ σ.map FinBasedSet.first.op) →
      v ≫ σ.map FinBasedSet.first.op = v' ≫ σ.map FinBasedSet.first.op → v = v')
    {X : 𝒳} {x : X ⟶ σ.obj (op (2 : ℕ))} {i d : σ.obj (op (1 : ℕ)) ⟶ X}
    (hx : F.IsStronglyCartesian (FinBasedSet.fold 2).op x)
    (hi : F.IsHomLift (𝟙 (op (1 : ℕ) : FinBasedSet.Skelᵒᵖ)) i)
    (hd : F.IsHomLift (𝟙 (op (1 : ℕ) : FinBasedSet.Skelᵒᵖ)) d)
    (hix : IsFirstFactor F σ (i ≫ x)) (hdx : d ≫ x = σ.map (FinBasedSet.fold 2).op)
    {B : 𝒳} {f g : σ.obj (op (1 : ℕ)) ⟶ B}
    (hf : F.IsHomLift (𝟙 (op (1 : ℕ) : FinBasedSet.Skelᵒᵖ)) f)
    (hg : F.IsHomLift (𝟙 (op (1 : ℕ) : FinBasedSet.Skelᵒᵖ)) g) :
    ∃! m : X ⟶ B,
      F.IsHomLift (𝟙 (op (1 : ℕ) : FinBasedSet.Skelᵒᵖ)) m ∧ i ≫ m = f ∧ d ≫ m = g := by
  obtain ⟨X', x', i', d', hx', hi', hd', hix', hdx', hm⟩ := h
  let φ : X ⟶ X' := Functor.IsStronglyCartesian.map F (FinBasedSet.fold 2).op x'
    (Category.id_comp (FinBasedSet.fold 2).op).symm x
  let ψ : X' ⟶ X := Functor.IsStronglyCartesian.map F (FinBasedSet.fold 2).op x
    (Category.id_comp (FinBasedSet.fold 2).op).symm x'
  have hφ : φ ≫ x' = x := Functor.IsStronglyCartesian.fac F (FinBasedSet.fold 2).op _ _ _
  have hψ : ψ ≫ x = x' := Functor.IsStronglyCartesian.fac F (FinBasedSet.fold 2).op _ _ _
  have hφ' : F.IsHomLift (𝟙 (op (1 : ℕ) : FinBasedSet.Skelᵒᵖ)) φ :=
    Functor.IsStronglyCartesian.map_isHomLift F (FinBasedSet.fold 2).op _ _ _
  have hψ' : F.IsHomLift (𝟙 (op (1 : ℕ) : FinBasedSet.Skelᵒᵖ)) ψ :=
    Functor.IsStronglyCartesian.map_isHomLift F (FinBasedSet.fold 2).op _ _ _
  have h1 : F.IsHomLift (𝟙 (op (1 : ℕ) : FinBasedSet.Skelᵒᵖ)) (𝟙 X) :=
    IsHomLift.id (IsHomLift.domain_eq F (FinBasedSet.fold 2).op x)
  have e1 : φ ≫ ψ = 𝟙 X := Functor.IsStronglyCartesian.ext F (FinBasedSet.fold 2).op x
    (𝟙 (op (1 : ℕ) : FinBasedSet.Skelᵒᵖ)) (by rw [Category.assoc, hψ, hφ, Category.id_comp])
  have e2 : i ≫ φ = i' := Functor.IsStronglyCartesian.ext F (FinBasedSet.fold 2).op x'
    (𝟙 (op (1 : ℕ) : FinBasedSet.Skelᵒᵖ)) (by rw [Category.assoc, hφ, hix.unique hU hix'])
  have e3 : d ≫ φ = d' := Functor.IsStronglyCartesian.ext F (FinBasedSet.fold 2).op x'
    (𝟙 (op (1 : ℕ) : FinBasedSet.Skelᵒᵖ)) (by rw [Category.assoc, hφ, hdx, hdx'])
  obtain ⟨m, ⟨hm1, hm2, hm3⟩, hm4⟩ := hm B f g hf hg
  refine ⟨φ ≫ m, ⟨inferInstance, ?_, ?_⟩, ?_⟩
  · rw [← Category.assoc, e2, hm2]
  · rw [← Category.assoc, e3, hm3]
  · rintro n ⟨hn1, hn2, hn3⟩
    have : ψ ≫ n = m := hm4 _ ⟨inferInstance, by rw [← e2, Category.assoc, ← Category.assoc φ, e1,
      Category.id_comp, hn2], by rw [← e3, Category.assoc, ← Category.assoc φ, e1,
      Category.id_comp, hn3]⟩
    rw [← this, ← Category.assoc, e1, Category.id_comp]

end Choices

end CategoryTheory

/-! ### Commutative monoids -/

namespace HopfAlgebraSanity

/-- A finite family of types. -/
structure TypeFamily where
  /-- The number of members. -/
  n : ℕ
  /-- The members. -/
  ty : Fin n → Type

namespace TypeFamily

/-- A map from the family `A` to the family `B` over a based map `β : ⟨B.n⟩ → ⟨A.n⟩`: for every
`i`, a function on the product of the `B j` with `β j = i`, with values in `A i`. -/
structure Hom (A B : TypeFamily) where
  /-- The based map. -/
  base : (show FinBasedSet.Skel from B.n) ⟶ (show FinBasedSet.Skel from A.n)
  /-- The functions. -/
  fn : ∀ i : Fin A.n, (∀ j : Fin B.n, base.hom.hom.toFun (some j) = some i → B.ty j) → A.ty i

theorem Hom.ext' {A B : TypeFamily} {f g : Hom A B} (h : f.base = g.base)
    (h' : ∀ i z, f.fn i z = g.fn i fun j hj => z j (h ▸ hj)) : f = g := by
  obtain ⟨b, f⟩ := f
  obtain ⟨b', g⟩ := g
  obtain rfl : b = b' := h
  congr
  funext i z
  exact h' i z

theorem Hom.congr_fn {A B : TypeFamily} {f g : Hom A B} (h : f = g) (i : Fin A.n)
    (z : ∀ j : Fin B.n, f.base.hom.hom.toFun (some j) = some i → B.ty j) :
    f.fn i z = g.fn i fun j hj => z j (h ▸ hj) := by
  subst h
  rfl

instance : Category TypeFamily where
  Hom := Hom
  id A := ⟨𝟙 _, fun i z => z i rfl⟩
  comp {A B C} f g := ⟨g.base ≫ f.base, fun i z => f.fn i fun j hj => g.fn j fun k hk =>
    z k (by
      change f.base.hom.hom.toFun (g.base.hom.hom.toFun (some k)) = some i
      rw [hk, hj])⟩
  id_comp f := rfl
  comp_id f := rfl
  assoc f g h := rfl

/-- The Cartesian presentation of the opposite of the category of types, with its coproduct. -/
def proj : TypeFamily ⥤ FinBasedSet.Skelᵒᵖ where
  obj A := op A.n
  map f := f.base.op

theorem base_eq {A B : TypeFamily} (f : proj.obj A ⟶ proj.obj B) (φ : A ⟶ B)
    (h : proj.IsHomLift f φ) : φ.base = f.unop :=
  (congrArg Quiver.Hom.unop (IsHomLift.eq_of_isHomLift proj f φ)).symm

theorem isHomLift {A B : TypeFamily} (f : proj.obj A ⟶ proj.obj B) (φ : A ⟶ B)
    (h : φ.base = f.unop) : proj.IsHomLift f φ := by
  obtain rfl : f = proj.map φ := congrArg Quiver.Hom.op h.symm
  infer_instance

end TypeFamily

open TypeFamily

variable (M : Type) [CommMonoid M]

/-- The product of the members of a family over a fibre of a based map. -/
def fibreProd {m n : ℕ} (β : Option (Fin m) → Option (Fin n)) (i : Fin n)
    (z : ∀ j : Fin m, β (some j) = some i → M) : M :=
  ∏ j : {j : Fin m // β (some j) = some i}, z j.1 j.2

theorem isSome_of_comp {l m n : ℕ} {γ : Option (Fin l) → Option (Fin m)}
    {β : Option (Fin m) → Option (Fin n)} (hβ : β none = none) {i : Fin n} {k : Fin l}
    (h : β (γ (some k)) = some i) : (γ (some k)).isSome := by
  by_contra h'
  rw [Option.not_isSome_iff_eq_none.1 h', hβ] at h
  exact Option.some_ne_none i h.symm

/-- The fibre of a composite is the sum of the fibres. -/
def fibreEquiv {l m n : ℕ} (γ : Option (Fin l) → Option (Fin m))
    (β : Option (Fin m) → Option (Fin n)) (hβ : β none = none) (i : Fin n) :
    {k : Fin l // β (γ (some k)) = some i} ≃
      Σ j : {j : Fin m // β (some j) = some i}, {k : Fin l // γ (some k) = some j.1} where
  toFun k := ⟨⟨(γ (some k.1)).get (isSome_of_comp hβ k.2), by rw [Option.some_get]; exact k.2⟩,
    ⟨k.1, (Option.some_get _).symm⟩⟩
  invFun p := ⟨p.2.1, by rw [p.2.2, p.1.2]⟩
  left_inv k := rfl
  right_inv p := Sigma.subtype_ext (Subtype.ext (Option.some_injective _
    ((Option.some_get _).trans p.2.2))) rfl

theorem fibreProd_comp {l m n : ℕ} (γ : Option (Fin l) → Option (Fin m))
    (β : Option (Fin m) → Option (Fin n)) (hβ : β none = none) (i : Fin n)
    (z : ∀ k : Fin l, β (γ (some k)) = some i → M) :
    fibreProd M (β ∘ γ) i z = fibreProd M β i fun j hj => fibreProd M γ j fun k hk =>
      z k (by rw [hk, hj]) := by
  unfold fibreProd
  rw [← Fintype.prod_sigma' (fun (j : {j : Fin m // β (some j) = some i})
    (k : {k : Fin l // γ (some k) = some j.1}) => z k.1 (by rw [k.2, j.2]))]
  exact Fintype.prod_equiv (fibreEquiv γ β hβ i) _ _ fun k => rfl

/-- The commutative monoid `M` as a section: `⟨n⟩ ↦ (M, …, M)`, with the products over the
fibres. -/
def monoidSection : FinBasedSet.Skelᵒᵖ ⥤ TypeFamily where
  obj n := ⟨n.unop, fun _ => M⟩
  map {m n} f := ⟨f.unop, fun i z => fibreProd M f.unop.hom.hom.toFun i z⟩
  map_id n := Hom.ext' rfl fun i z => by
    change fibreProd M id i z = z i rfl
    unfold fibreProd
    rw [Fintype.prod_eq_single (⟨i, rfl⟩ : {j : Fin _ // id (some j) = some i})]
    rintro ⟨j, hj⟩ h
    exact absurd (Subtype.ext (Option.some_injective _ (show some j = some i from hj))) h
  map_comp f g := Hom.ext' rfl fun i z => fibreProd_comp M _ _ f.unop.hom.hom.map_point i z

/-- `M × M`, which is `M ⊗ M`. -/
def square : TypeFamily := ⟨1, fun _ => M × M⟩

theorem fold_eq (j : Fin 2) (i : Fin 1) : (FinBasedSet.fold 2).hom.hom.toFun (some j) = some i := by
  change some (0 : Fin 1) = some i
  rw [Subsingleton.elim i 0]

/-- The map from `M × M` to the pair `(M, M)`. -/
def toPair : square M ⟶ (monoidSection M).obj (op (2 : ℕ)) where
  base := FinBasedSet.fold 2
  fn _ z := (z (0 : Fin 2) (fold_eq _ _), z (1 : Fin 2) (fold_eq _ _))

/-- The first projection of `M × M`. -/
def firstInc : (monoidSection M).obj (op (1 : ℕ)) ⟶ square M where
  base := 𝟙 _
  fn i z := (z i rfl).1

/-- The multiplication of `M`. -/
def comult : (monoidSection M).obj (op (1 : ℕ)) ⟶ square M where
  base := 𝟙 _
  fn i z := (z i rfl).1 * (z i rfl).2

theorem isStronglyCartesian_toPair :
    proj.IsStronglyCartesian (FinBasedSet.fold 2).op (toPair M) where
  toIsHomLift := IsHomLift.map proj (toPair M)
  universal_property' {A} g φ hφ := by
    have hb : φ.base = FinBasedSet.fold 2 ≫ g.unop :=
      base_eq (B := (monoidSection M).obj (op (2 : ℕ))) (g ≫ (FinBasedSet.fold 2).op) φ hφ
    have hb' : ∀ j, φ.base.hom.hom.toFun (some j) = g.unop.hom.hom.toFun (some (0 : Fin 1)) :=
      fun j => by rw [hb]; rfl
    refine ⟨⟨g.unop, fun i (z : ∀ j : Fin 1, _ → M × M) => φ.fn i fun (j : Fin 2) hj =>
      if j = 0 then (z 0 ((hb' j).symm.trans hj)).1 else (z 0 ((hb' j).symm.trans hj)).2⟩,
      ⟨isHomLift (B := square M) g _ rfl, ?_⟩, ?_⟩
    · refine Hom.ext' hb.symm fun i z => congrArg (φ.fn i) ?_
      funext j hj
      fin_cases j <;> rfl
    · rintro χ ⟨hχ, h⟩
      have hb1 : χ.base = g.unop := base_eq (B := square M) g χ hχ
      subst h
      refine Hom.ext' hb1 fun i z => congrArg (χ.fn i) ?_
      funext (j : Fin 1) hj
      obtain rfl : j = 0 := Subsingleton.elim j 0
      rfl

/-- The pair `(M, 1)`. -/
def withUnit : TypeFamily := ⟨2, fun j => if j = 0 then M else Unit⟩

/-- `M = M × 1`, over the fold map. -/
def toWithUnit : (monoidSection M).obj (op (1 : ℕ)) ⟶ withUnit M where
  base := FinBasedSet.fold 2
  fn _ z := z (0 : Fin 2) (fold_eq _ _)

/-- The map from `(M, 1)` to `(M, M)`. -/
def ofWithUnit : withUnit M ⟶ (monoidSection M).obj (op (2 : ℕ)) where
  base := 𝟙 _
  fn i z := match i with
    | (0 : Fin 2) => z (0 : Fin 2) rfl
    | (1 : Fin 2) => ()

theorem fibreProd_first (i : Fin 2)
    (z : ∀ k : Fin 1, FinBasedSet.first.hom.hom.toFun (some k) = some i → M) (h : i = 0) :
    fibreProd M FinBasedSet.first.hom.hom.toFun i z = z 0 (congrArg some h.symm) := by
  subst h
  unfold fibreProd
  exact Fintype.prod_eq_single
    (⟨0, rfl⟩ : {j : Fin 1 // FinBasedSet.first.hom.hom.toFun (some j) = some (0 : Fin 2)})
    fun k h => absurd (Subtype.ext (Subsingleton.elim _ _)) h

theorem fibreProd_first_one (i : Fin 2) (hi : i = 1)
    (z : ∀ k : Fin 1, FinBasedSet.first.hom.hom.toFun (some k) = some i → M) :
    fibreProd M FinBasedSet.first.hom.hom.toFun i z = 1 := by
  subst hi
  have : IsEmpty {j : Fin 1 // FinBasedSet.first.hom.hom.toFun (some j) = some (1 : Fin 2)} :=
    ⟨fun k => absurd (Option.some_injective _ k.2) (show ¬ (0 : Fin 2) = 1 by decide)⟩
  exact Fintype.prod_empty _

theorem ofWithUnit_fn (z : ∀ k : Fin 1,
    (ofWithUnit M ≫ (monoidSection M).map FinBasedSet.first.op).base.hom.hom.toFun (some k) =
      some (0 : Fin 2) → M) :
    (ofWithUnit M ≫ (monoidSection M).map FinBasedSet.first.op).fn (0 : Fin 2) z = z 0 rfl :=
  fibreProd_first M 0 z rfl

theorem isStronglyCartesian_ofWithUnit :
    proj.IsStronglyCartesian FinBasedSet.first.op
      (ofWithUnit M ≫ (monoidSection M).map FinBasedSet.first.op) where
  toIsHomLift := IsHomLift.map proj (ofWithUnit M ≫ (monoidSection M).map FinBasedSet.first.op)
  universal_property' {A} g φ hφ := by
    have hb : φ.base = FinBasedSet.first ≫ g.unop :=
      base_eq (B := (monoidSection M).obj (op (1 : ℕ))) (g ≫ FinBasedSet.first.op) φ hφ
    have hb' : φ.base.hom.hom.toFun (some (0 : Fin 1)) =
        g.unop.hom.hom.toFun (some (0 : Fin 2)) := by
      rw [hb]; rfl
    refine ⟨⟨g.unop, fun i (z : ∀ j : Fin 2, _ → _) => φ.fn i fun (j : Fin 1) hj =>
      z 0 (hb'.symm.trans ((congrArg (fun k : Fin 1 => φ.base.hom.hom.toFun (some k))
        (Subsingleton.elim 0 j)).trans hj))⟩,
      ⟨isHomLift (B := withUnit M) g _ rfl, ?_⟩, ?_⟩
    · refine Hom.ext' hb.symm fun i z => congrArg (φ.fn i) ?_
      funext (j : Fin 1) hj
      obtain rfl : j = 0 := Subsingleton.elim j 0
      exact ofWithUnit_fn M _
    · rintro χ ⟨hχ, h⟩
      have hb1 : χ.base = g.unop := base_eq (B := withUnit M) g χ hχ
      subst h
      refine Hom.ext' hb1 fun i z => congrArg (χ.fn i) ?_
      funext (j : Fin 2) hj
      exact match j, hj with
        | (0 : Fin 2), hj => (ofWithUnit_fn M fun _ _ => z (0 : Fin 2) hj).symm
        | (1 : Fin 2), hj => rfl

/-- The first projection of `M × M` is the inclusion of the first factor. -/
theorem isFirstFactor_firstInc : IsFirstFactor proj (monoidSection M) (firstInc M ≫ toPair M) := by
  refine ⟨withUnit M, toWithUnit M, ofWithUnit M, IsHomLift.map proj (toWithUnit M),
    IsHomLift.map proj (ofWithUnit M), isStronglyCartesian_ofWithUnit M, ?_, ?_⟩
  · refine Hom.ext' FinBasedSet.first_fold fun i z => ?_
    obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) i 0
    exact ofWithUnit_fn M fun k hk => z k (congrArg (FinBasedSet.fold 2).hom.hom.toFun hk)
  · rfl

theorem map_first_fn_one (j : Fin 2) (hj : j = 1)
    (z : ∀ k : Fin 1, ((monoidSection M).map FinBasedSet.first.op).base.hom.hom.toFun (some k) =
      some j → M) : ((monoidSection M).map FinBasedSet.first.op).fn j z = (1 : M) :=
  fibreProd_first_one M j hj z

theorem map_first_fn_zero (j : Fin 2) (hj : j = 0)
    (z : ∀ k : Fin 1, ((monoidSection M).map FinBasedSet.first.op).base.hom.hom.toFun (some k) =
      some j → M) : ((monoidSection M).map FinBasedSet.first.op).fn j z =
        z 0 (congrArg some hj.symm) :=
  fibreProd_first M j z hj

variable {ty : Fin 2 → Type}

/-- A map of pairs of types over the identity. -/
def pairMap {ty' : Fin 2 → Type}
    (f : ∀ i : Fin 2, (∀ j : Fin 2, (some j : Option (Fin 2)) = some i → ty' j) → ty i) :
    (⟨2, ty⟩ : TypeFamily) ⟶ ⟨2, ty'⟩ :=
  ⟨𝟙 _, f⟩

/-- If `(A, B) ⟶ (M, M) ⟶ M` is Cartesian over `⟨1⟩ → ⟨2⟩`, then `B` has one element. -/
theorem eq_one_of_isStronglyCartesian
    (f : ∀ i : Fin 2, (∀ j : Fin 2, (some j : Option (Fin 2)) = some i → M) → ty i)
    (hy : proj.IsStronglyCartesian FinBasedSet.first.op
      ((show _ ⟶ (monoidSection M).obj (op (2 : ℕ)) from pairMap f) ≫
        (monoidSection M).map FinBasedSet.first.op)) (w : ty 1) : w = f 1 fun _ _ => 1 := by
  let χ : (⟨2, fun _ => Prop⟩ : TypeFamily) ⟶ ⟨2, ty⟩ :=
    pairMap fun i z => i = (0 : Fin 2) ∨ z i rfl = f i fun _ _ => 1
  let χ' : (⟨2, fun _ => Prop⟩ : TypeFamily) ⟶ ⟨2, ty⟩ := pairMap fun i z => True
  have e : χ ≫ (show _ ⟶ (monoidSection M).obj (op (2 : ℕ)) from pairMap f) ≫
        (monoidSection M).map FinBasedSet.first.op =
      χ' ≫ (show _ ⟶ (monoidSection M).obj (op (2 : ℕ)) from pairMap f) ≫
        (monoidSection M).map FinBasedSet.first.op := by
    refine Hom.ext' rfl fun i z => eq_true ?_
    exact match i, z with
      | (0 : Fin 2), z => Or.inl rfl
      | (1 : Fin 2), z => Or.inr (congrArg (f 1) (funext fun j => funext fun hj =>
        map_first_fn_one M j (Option.some_injective _ hj) _))
  have l : proj.IsHomLift (𝟙 (op (2 : ℕ) : FinBasedSet.Skelᵒᵖ)) χ := IsHomLift.map proj χ
  have l' : proj.IsHomLift (𝟙 (op (2 : ℕ) : FinBasedSet.Skelᵒᵖ)) χ' := IsHomLift.map proj χ'
  have key : χ = χ' := Functor.IsStronglyCartesian.ext proj FinBasedSet.first.op _
    (𝟙 (op (2 : ℕ) : FinBasedSet.Skelᵒᵖ)) e
  have h1 : ((1 : Fin 2) = 0 ∨ w = f 1 fun _ _ => 1) = True :=
    Hom.congr_fn key (1 : Fin 2) fun j hj => (Option.some_injective _ hj) ▸ w
  exact (of_eq_true h1).resolve_left (by decide)

/-- A map from `(M, 1)` to `(M, M)` is determined by its first component. -/
theorem eq_of_comp_first (Y : TypeFamily) (v v' : Y ⟶ (monoidSection M).obj (op (2 : ℕ)))
    (hv : proj.IsHomLift (𝟙 (op (2 : ℕ) : FinBasedSet.Skelᵒᵖ)) v)
    (hv' : proj.IsHomLift (𝟙 (op (2 : ℕ) : FinBasedSet.Skelᵒᵖ)) v')
    (hy : proj.IsStronglyCartesian FinBasedSet.first.op
      (v ≫ (monoidSection M).map FinBasedSet.first.op))
    (h : v ≫ (monoidSection M).map FinBasedSet.first.op =
      v' ≫ (monoidSection M).map FinBasedSet.first.op) : v = v' := by
  obtain ⟨n, ty⟩ := Y
  obtain rfl : n = 2 :=
    congrArg unop (IsHomLift.domain_eq proj (𝟙 (op (2 : ℕ) : FinBasedSet.Skelᵒᵖ)) v)
  have b : v.base = 𝟙 _ :=
    base_eq (A := ⟨2, ty⟩) (B := (monoidSection M).obj (op (2 : ℕ))) (𝟙 _) v hv
  have b' : v'.base = 𝟙 _ :=
    base_eq (A := ⟨2, ty⟩) (B := (monoidSection M).obj (op (2 : ℕ))) (𝟙 _) v' hv'
  obtain ⟨b, f⟩ := v
  obtain ⟨b', f'⟩ := v'
  subst b b'
  have hw := eq_one_of_isStronglyCartesian M f hy
  refine Hom.ext' rfl fun i z => ?_
  exact match i, z with
    | (0 : Fin 2), z => by
      have h0 : f 0 (fun j hj => ((monoidSection M).map FinBasedSet.first.op).fn j
          fun _ _ => z (0 : Fin 2) rfl) = f' 0 (fun j hj =>
            ((monoidSection M).map FinBasedSet.first.op).fn j fun _ _ => z (0 : Fin 2) rfl) :=
        Hom.congr_fn h (0 : Fin 2) fun _ _ => z (0 : Fin 2) rfl
      have e : (fun (j : Fin 2) (hj : some j = some 0) =>
          ((monoidSection M).map FinBasedSet.first.op).fn j fun _ _ => z (0 : Fin 2) rfl) = z := by
        funext j hj
        obtain rfl : j = 0 := Option.some_injective _ hj
        exact map_first_fn_zero M 0 rfl _
      exact (congrArg (f 0) e).symm.trans (h0.trans (congrArg (f' 0) e))
    | (1 : Fin 2), z => (hw _).trans (hw _).symm

theorem comult_toPair : comult M ≫ toPair M = (monoidSection M).map (FinBasedSet.fold 2).op :=
  Hom.ext' rfl fun i z => by
    change (_ : M) * (_ : M) = fibreProd M (FinBasedSet.fold 2).hom.hom.toFun i z
    unfold fibreProd
    exact (Fin.prod_univ_two fun j => z j (fold_eq j i)).symm.trans
      (Fintype.prod_equiv (Equiv.subtypeUnivEquiv fun j => fold_eq j i) _ _ fun _ => rfl).symm

/-- A commutative monoid, as a coalgebra of the opposite of the category of types, is a cogroup
exactly when it is a group. -/
theorem isCogroupSection_monoidSection_iff :
    IsCogroupSection proj (monoidSection M) ↔ ∀ a : M, IsUnit a := by
  constructor
  · intro h a
    let B : TypeFamily := ⟨1, fun _ => Unit⟩
    let f : M → ((monoidSection M).obj (op (1 : ℕ)) ⟶ B) := fun b => ⟨𝟙 _, fun _ _ => b⟩
    obtain ⟨m, ⟨hm, h1, h2⟩, -⟩ := h.existsUnique (eq_of_comp_first M)
      (isStronglyCartesian_toPair M) (IsHomLift.map proj (firstInc M))
      (IsHomLift.map proj (comult M)) (isFirstFactor_firstInc M) (comult_toPair M)
      (IsHomLift.map proj (f a)) (IsHomLift.map proj (f 1))
    have h3 := Hom.congr_fn h1 (0 : Fin 1) fun _ _ => ()
    have h4 := Hom.congr_fn h2 (0 : Fin 1) fun _ _ => ()
    refine IsUnit.of_mul_eq_one (m.fn (0 : Fin 1) fun _ _ => ()).2 ?_
    exact (congrArg (fun b : M => b * _) h3.symm).trans h4
  · intro h
    refine ⟨square M, toPair M, firstInc M, comult M, isStronglyCartesian_toPair M,
      IsHomLift.map proj (firstInc M), IsHomLift.map proj (comult M), isFirstFactor_firstInc M,
      comult_toPair M, fun B f g hf hg => ?_⟩
    obtain ⟨n, ty⟩ := B
    obtain rfl : n = 1 := congrArg unop
      (IsHomLift.codomain_eq proj (𝟙 (op (1 : ℕ) : FinBasedSet.Skelᵒᵖ)) f)
    have b : f.base = 𝟙 _ :=
      base_eq (A := (monoidSection M).obj (op (1 : ℕ))) (B := ⟨1, ty⟩) (𝟙 _) f hf
    have b' : g.base = 𝟙 _ :=
      base_eq (A := (monoidSection M).obj (op (1 : ℕ))) (B := ⟨1, ty⟩) (𝟙 _) g hg
    obtain ⟨b, f⟩ := f
    obtain ⟨b', g⟩ := g
    subst b b'
    choose u hu using h
    have hu' : ∀ a b : M, a * (↑(u a)⁻¹ * b) = b := fun a b =>
      (congrArg (fun c => c * (↑(u a)⁻¹ * b)) (hu a).symm).trans (Units.mul_inv_cancel_left _ _)
    have hu'' : ∀ a b : M, ↑(u a)⁻¹ * (a * b) = b := fun a b =>
      (congrArg (fun c => ↑(u a)⁻¹ * (c * b)) (hu a).symm).trans (Units.inv_mul_cancel_left _ _)
    let m : square M ⟶ ⟨1, ty⟩ :=
      ⟨𝟙 _, fun i z => (f i z, (↑(u (f i z))⁻¹ : M) * (show M from g i z))⟩
    refine ⟨m, ⟨IsHomLift.map proj m, rfl, Hom.ext' rfl fun i z => hu' (f i z) (g i z)⟩, ?_⟩
    rintro m' ⟨hm', h1, h2⟩
    have b : m'.base = 𝟙 _ := base_eq (A := square M) (B := ⟨1, ty⟩) (𝟙 _) m' hm'
    obtain ⟨b', p⟩ := m'
    subst b
    have h1' : ∀ i z, (p i z).1 = f i z := fun i z => Hom.congr_fn h1 i z
    have h2' : ∀ i z, (p i z).1 * (p i z).2 = g i z := fun i z => Hom.congr_fn h2 i z
    refine Hom.ext' rfl fun i z => Prod.ext (h1' i z) ?_
    change (p i z).2 = (↑(u (f i z))⁻¹ : M) * (show M from g i z)
    rw [← h2' i z, ← h1' i z]
    exact (hu'' _ _).symm

/-- On a set of two elements, addition modulo two gives a cogroup. -/
theorem isCogroupSection_multiplicative_zmod_two :
    IsCogroupSection proj (monoidSection (Multiplicative (ZMod 2))) :=
  (isCogroupSection_monoidSection_iff _).2 fun a => Group.isUnit a

/-- On a set of two elements, multiplication modulo two does not give a cogroup. -/
theorem not_isCogroupSection_zmod_two : ¬ IsCogroupSection proj (monoidSection (ZMod 2)) :=
  fun h => not_isUnit_zero ((isCogroupSection_monoidSection_iff _).1 h 0)

end HopfAlgebraSanity

/-! ### The terminal symmetric monoidal ∞-category -/

namespace CategoryTheory

variable {𝒳 : Type u} [Category.{v} 𝒳] {F : 𝒳 ⥤ FinBasedSet.Skelᵒᵖ} {σ : FinBasedSet.Skelᵒᵖ ⥤ 𝒳}

theorem isStronglyCartesian_of_fullyFaithful [F.Full] [F.Faithful] {R S : FinBasedSet.Skelᵒᵖ}
    {a b : 𝒳} (f : R ⟶ S) (φ : a ⟶ b) [h : F.IsHomLift f φ] : F.IsStronglyCartesian f φ where
  universal_property' {a'} g φ' hφ' := by
    obtain ⟨⟩ := h
    have e : g ≫ F.map φ = F.map φ' := IsHomLift.eq_of_isHomLift F (g ≫ F.map φ) φ'
    refine ⟨F.preimage g, ⟨?_, F.map_injective (by rw [F.map_comp, F.map_preimage, e])⟩, ?_⟩
    · have := IsHomLift.map F (F.preimage g)
      rwa [F.map_preimage] at this
    · rintro χ ⟨hχ, -⟩
      exact F.map_injective (by rw [F.map_preimage, ← IsHomLift.eq_of_isHomLift F g χ])

theorem isHomLift_of_comp_eq (h : σ ⋙ F = 𝟭 _) {m n : FinBasedSet.Skelᵒᵖ} (f : m ⟶ n) :
    F.IsHomLift f (σ.map f) :=
  IsHomLift.of_fac' F _ _ (congrArg (fun G => G.obj m) h) (congrArg (fun G => G.obj n) h)
    (Functor.congr_hom h f)

theorem isCogroupSection_of_fullyFaithful [F.Full] [F.Faithful] (h : σ ⋙ F = 𝟭 _) :
    IsCogroupSection F σ := by
  have h1 := isHomLift_of_comp_eq h (FinBasedSet.fold 2).op
  have h2 := isHomLift_of_comp_eq h FinBasedSet.first.op
  have h3 : F.IsHomLift (𝟙 (op (1 : ℕ) : FinBasedSet.Skelᵒᵖ)) (𝟙 (σ.obj (op (1 : ℕ)))) :=
    IsHomLift.id (congrArg (fun G => G.obj (op (1 : ℕ))) h)
  have h4 : F.IsHomLift (𝟙 (op (2 : ℕ) : FinBasedSet.Skelᵒᵖ)) (𝟙 (σ.obj (op (2 : ℕ)))) :=
    IsHomLift.id (congrArg (fun G => G.obj (op (2 : ℕ))) h)
  refine ⟨σ.obj (op (1 : ℕ)), σ.map (FinBasedSet.fold 2).op, 𝟙 _, 𝟙 _,
    isStronglyCartesian_of_fullyFaithful _ _, h3, h3,
    ⟨_, σ.map (FinBasedSet.fold 2).op, 𝟙 _, h1, h4, ?_, ?_, ?_⟩, Category.id_comp _,
    fun B f g hf hg => ?_⟩
  · rw [Category.id_comp]
    exact isStronglyCartesian_of_fullyFaithful _ _
  · rw [Category.id_comp, ← σ.map_comp, ← op_comp, FinBasedSet.first_fold, op_id, σ.map_id]
  · rw [Category.id_comp, Category.comp_id]
  · have e : f = g := F.map_injective (by
      rw [IsHomLift.fac' F (𝟙 (op (1 : ℕ) : FinBasedSet.Skelᵒᵖ)) f,
        IsHomLift.fac' F (𝟙 (op (1 : ℕ) : FinBasedSet.Skelᵒᵖ)) g])
    exact ⟨f, ⟨hf, Category.id_comp _, (Category.id_comp _).trans e⟩,
      fun m hm => (Category.id_comp _).symm.trans hm.2.1⟩

end CategoryTheory

namespace SSet

variable {E : SSet.{u}}
  {r : E ⟶ nerve (AsSmall.{u} FinBasedSet.Skel) ⊗ nerve (AsSmall.{u} FinBasedSet.Skel)ᵒᵖ}

theorem nerveToHomotopyCategory_desc (D : Type u) [Category.{u} D] :
    nerveToHomotopyCategory D ⋙
      Truncated.HomotopyCategory.descOfTruncation ((truncation 2).map (𝟙 (nerve D))) = 𝟭 D := by
  refine CategoryTheory.Functor.hext (fun x => rfl) fun x y f => heq_of_eq ?_
  refine (Truncated.HomotopyCategory.descOfTruncation_map_homMk _ _).trans ?_
  exact nerve.homEquiv_edgeMk f

theorem desc_nerveToHomotopyCategory (D : Type u) [Category.{u} D] :
    Truncated.HomotopyCategory.descOfTruncation ((truncation 2).map (𝟙 (nerve D))) ⋙
      nerveToHomotopyCategory D = 𝟭 _ := by
  refine Truncated.HomotopyCategory.functor_ext (fun x =>
    congrArg Truncated.HomotopyCategory.mk (nerveEquiv.symm_apply_apply x)) fun x y e => ?_
  obtain ⟨x, rfl⟩ := nerveEquiv.symm.surjective x
  obtain ⟨y, rfl⟩ := nerveEquiv.symm.surjective y
  obtain ⟨f, hf⟩ := nerve.edgeMk_surjective (Edge.ofTruncated e)
  obtain rfl : (nerve.edgeMk f).toTruncated = e := congrArg Edge.toTruncated hf
  refine (congrArg (nerveToHomotopyCategory D).map
    ((Truncated.HomotopyCategory.descOfTruncation_map_homMk _ _).trans
      (nerve.homEquiv_edgeMk f))).trans ?_
  exact ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- A bialgebra object is a section also on homotopy categories. -/
theorem BialgebraObject.homotopySection_comp (H : BialgebraObject r) :
    H.homotopySection ⋙ homotopyAlgebraFamilyProj r = 𝟭 _ := by
  have h : (hoFunctor.map H.sec).toFunctor ⋙
      Truncated.HomotopyCategory.descOfTruncation ((truncation 2).map (commAlgebraFamilyProj r)) =
      Truncated.HomotopyCategory.descOfTruncation ((truncation 2).map (𝟙 _)) := by
    refine (Truncated.HomotopyCategory.descOfTruncation_comp _ _).symm.trans ?_
    rw [← Functor.map_comp]
    exact congrArg (fun φ => Truncated.HomotopyCategory.descOfTruncation ((truncation 2).map φ))
      H.sec_proj
  refine (congrArg (fun G => AsSmall.up.op ⋙ nerveToHomotopyCategory _ ⋙ G ⋙ AsSmall.down.op)
    h).trans ?_
  exact congrArg (fun G => AsSmall.up.op ⋙ G ⋙ AsSmall.down.op)
    (nerveToHomotopyCategory_desc (AsSmall.{u} FinBasedSet.Skel)ᵒᵖ)

theorem isEquivalence_desc (D : Type u) [Category.{u} D] :
    (Truncated.HomotopyCategory.descOfTruncation
      ((truncation 2).map (𝟙 (nerve D)))).IsEquivalence :=
  (CategoryTheory.Equivalence.mk _ (nerveToHomotopyCategory D)
    (eqToIso (desc_nerveToHomotopyCategory D).symm)
    (eqToIso (nerveToHomotopyCategory_desc D))).isEquivalence_functor

theorem isEquivalence_homotopyAlgebraFamilyProj [IsIso (commAlgebraFamilyProj r)] :
    (homotopyAlgebraFamilyProj r).IsEquivalence := by
  have h : (hoFunctor.map (commAlgebraFamilyProj r)).toFunctor.IsEquivalence :=
    (Cat.equivOfIso (asIso (hoFunctor.map (commAlgebraFamilyProj r)))).isEquivalence_functor
  have e : Truncated.HomotopyCategory.descOfTruncation
      ((truncation 2).map (commAlgebraFamilyProj r)) =
      (hoFunctor.map (commAlgebraFamilyProj r)).toFunctor ⋙
        Truncated.HomotopyCategory.descOfTruncation ((truncation 2).map (𝟙 _)) :=
    Truncated.HomotopyCategory.descOfTruncation_comp ((truncation 2).map (commAlgebraFamilyProj r))
      ((truncation 2).map (𝟙 _))
  have h' : (Truncated.HomotopyCategory.descOfTruncation
      ((truncation 2).map (commAlgebraFamilyProj r))).IsEquivalence := by
    rw [e]
    exact @Functor.isEquivalence_trans _ _ _ _ _ _ _ _ h (isEquivalence_desc _)
  exact @Functor.isEquivalence_trans _ _ _ _ _ _ _ AsSmall.down.op h'
    (AsSmall.equiv (C := FinBasedSet.Skel)).op.isEquivalence_inverse

/-- The bialgebra object of the terminal symmetric monoidal ∞-category is a Hopf algebra. -/
theorem isHopfAlgebra_terminalBialgebra :
    AffineLineSanity.terminalBialgebra.{u}.IsHopfAlgebra := by
  have := isEquivalence_homotopyAlgebraFamilyProj
    (r := 𝟙 (nerve (AsSmall.{u} FinBasedSet.Skel) ⊗ nerve (AsSmall.{u} FinBasedSet.Skel)ᵒᵖ))
  exact isCogroupSection_of_fullyFaithful (BialgebraObject.homotopySection_comp _)

end SSet

end
