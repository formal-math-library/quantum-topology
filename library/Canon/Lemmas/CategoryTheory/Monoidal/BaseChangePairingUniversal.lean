import Canon.Lemmas.CategoryTheory.Monoidal.BaseChangeProjectionDual

/-!
# The universal map out of an exterior product with a dualisable object

In the situation of base change and the projection formula against a dualisable object `n`, a
universal map `g r ⊗ n ⟶ c` gives a map `p (x ⊗ f r) ⊗ q n ⟶ p x ⊗ q c`, and this map is
universal too.  So for a functor `H` isomorphic to `b ↦ p (E b) ⊗ q n`, `E` an equivalence, with
a right adjoint `K`, the transpose `b ⟶ K (p x ⊗ q c)` of such a map is invertible (Ben-Zvi,
Francis and Nadler, proof of Theorem 4.7).

## Main results

* `CategoryTheory.Adjunction.bijective_pairing_baseChange`: the map is universal.
* `CategoryTheory.Adjunction.isIso_unit_comp_map_of_pairing`: its transpose is invertible.
* `CategoryTheory.Adjunction.isIso_unit_comp_map_of_faces`: the form given by two faces.
-/

universe v₁ v₂ v₃ v₄ v₅ v₆ u₁ u₂ u₃ u₄ u₅ u₆

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

namespace CategoryTheory.Adjunction

/-- A map `θ : H b ⟶ t` has invertible transpose exactly when it is universal. -/
theorem isIso_unit_comp_map_iff_bijective {B : Type u₁} [Category.{v₁} B] {T : Type u₂}
    [Category.{v₂} T] {H : B ⥤ T} {K : T ⥤ B} (adj : H ⊣ K) {b : B} {t : T} (θ : H.obj b ⟶ t) :
    IsIso (adj.unit.app b ≫ K.map θ) ↔
      ∀ V, Function.Bijective fun z : V ⟶ b => H.map z ≫ θ := by
  rw [show adj.unit.app b ≫ K.map θ = adj.homEquiv b t θ from (adj.homEquiv_unit b t θ).symm,
    isIso_iff_yoneda_map_bijective]
  refine forall_congr' fun V => ?_
  refine Iff.trans ?_ ((adj.homEquiv V t).bijective.of_comp_iff' _)
  refine iff_of_eq (congrArg Function.Bijective (funext fun z => ?_))
  exact (adj.homEquiv_naturality_left z θ).symm

variable {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B] [MonoidalCategory B]
  {C : Type u₃} [Category.{v₃} C] [MonoidalCategory C]
  {T : Type u₄} [Category.{v₄} T] [MonoidalCategory T]
  {g : A ⥤ C} {g' : C ⥤ A} (adjg : g ⊣ g') {f : A ⥤ B}
  {p : B ⥤ T} [p.Monoidal] {p' : T ⥤ B} (adjp : p ⊣ p') {q : C ⥤ T} [q.Monoidal]
  (e : f ⋙ p ⟶ g ⋙ q) {n n' : C}

include adjg adjp in
/-- **The universal map out of `p (x ⊗ f r) ⊗ q n`.**  If `g - ⊗ n` has the universal map `ε₀`
into `c` at `r` and the exchange and projection maps are invertible, the induced map
`p (x ⊗ f r) ⊗ q n ⟶ p x ⊗ q c` is universal. -/
theorem bijective_pairing_baseChange [ExactPairing n n'] {x : B} {c : C} {r : A}
    (ε₀ : g.obj r ⊗ n ⟶ c) (h₀ : ∀ V, Function.Bijective fun z : V ⟶ r => g.map z ▷ n ≫ ε₀)
    [IsIso (exchangeMap adjg adjp e (c ⊗ n'))]
    [IsIso (adjp.projectionMap x (q.obj (c ⊗ n')))] (V : B) :
    Function.Bijective fun z : V ⟶ x ⊗ f.obj r => p.map z ▷ q.obj n ≫
      δ p x (f.obj r) ▷ q.obj n ≫ (α_ _ _ _).hom ≫
        p.obj x ◁ (e.app r ▷ q.obj n ≫ μ q (g.obj r) n ≫ q.map ε₀) := by
  let := Functor.Monoidal.mapExactPairing q n n'
  obtain ⟨ε₁, h₁⟩ := adjp.exists_universal_pairing (n := q.obj n) (n' := q.obj n')
    (p.obj x ⊗ q.obj c)
  obtain ⟨d, hd⟩ := (h₁ (x ⊗ f.obj r)).2 (δ p x (f.obj r) ▷ q.obj n ≫ (α_ _ _ _).hom ≫
    p.obj x ◁ (e.app r ▷ q.obj n ≫ μ q (g.obj r) n ≫ q.map ε₀))
  have := isIso_of_universal_pairing_baseChange (n' := n') adjg adjp e ε₀ ε₁ h₀ h₁ d hd
  refine (congrArg Function.Bijective (funext fun z => ?_)).mp
    ((h₁ V).comp (Iso.homToEquiv (Z := V) (asIso d)).bijective)
  simp only [Function.comp_apply, Iso.homToEquiv_apply, asIso_hom, Functor.map_comp,
    comp_whiskerRight, Category.assoc]
  exact congrArg _ hd

variable {B₀ : Type u₅} [Category.{v₅} B₀] {T₀ : Type u₆} [Category.{v₆} T₀] {H : B₀ ⥤ T₀}
  {K : T₀ ⥤ B₀} (adj : H ⊣ K) {E : B₀ ⥤ B} [E.IsEquivalence] {J : T₀ ⥤ T} [J.IsEquivalence]

include adjg adjp in
/-- **The transpose is invertible.**  Let `H` be `b ↦ p (E b) ⊗ q n` up to the equivalences `E`
and `J`.  A map `θ : H b ⟶ t` which is the induced map `p (x ⊗ f r) ⊗ q n ⟶ p x ⊗ q c` up to
isomorphisms has invertible transpose `b ⟶ K t`. -/
theorem isIso_unit_comp_map_of_pairing [ExactPairing n n'] {x : B} {c : C} {r : A}
    (ε₀ : g.obj r ⊗ n ⟶ c) (h₀ : ∀ V, Function.Bijective fun z : V ⟶ r => g.map z ▷ n ≫ ε₀)
    [IsIso (exchangeMap adjg adjp e (c ⊗ n'))]
    [IsIso (adjp.projectionMap x (q.obj (c ⊗ n')))]
    (κ : H ⋙ J ≅ E ⋙ p ⋙ tensorRight (q.obj n)) {b : B₀} {t : T₀}
    (ι : E.obj b ≅ x ⊗ f.obj r) (ψ : J.obj t ≅ p.obj x ⊗ q.obj c) (θ : H.obj b ⟶ t)
    (hθ : J.map θ ≫ ψ.hom = κ.hom.app b ≫ p.map ι.hom ▷ q.obj n ≫
      δ p x (f.obj r) ▷ q.obj n ≫ (α_ _ _ _).hom ≫
        p.obj x ◁ (e.app r ▷ q.obj n ≫ μ q (g.obj r) n ≫ q.map ε₀)) :
    IsIso (adj.unit.app b ≫ K.map θ) := by
  refine (adj.isIso_unit_comp_map_iff_bijective θ).2 fun V => ?_
  let P := Functor.FullyFaithful.ofFullyFaithful E
  let Q := Functor.FullyFaithful.ofFullyFaithful J
  refine (Function.Bijective.of_comp_iff' ((Q.homEquiv (X := H.obj V) (Y := t)).trans
    (Iso.homCongr (κ.app V) ψ)).bijective _).1 ?_
  refine (congrArg Function.Bijective (funext fun z => ?_)).mp
    ((bijective_pairing_baseChange (n' := n') adjg adjp e ε₀ h₀ (E.obj V)).comp
      ((P.homEquiv (X := V) (Y := b)).trans ι.homToEquiv).bijective)
  have hz := κ.hom.naturality z
  dsimp [tensorRight] at hz
  change _ = κ.inv.app V ≫ J.map (H.map z ≫ θ) ≫ ψ.hom
  rw [Functor.map_comp, Category.assoc, hθ, reassoc_of% hz, Iso.inv_hom_id_app_assoc]
  simp only [Function.comp_apply, Equiv.trans_apply, Functor.FullyFaithful.homEquiv_apply,
    Iso.homToEquiv_apply, Functor.map_comp, comp_whiskerRight, Category.assoc]

include adjg adjp in
/-- **The transpose of the map given by two faces is invertible.**  Let `H` be
`b ↦ p (E b) ⊗ q (S b)` up to `J`, where `S` is constantly `n`.  Let two faces write `E b` as
`w ⊗ f r` and `d` as `g r ⊗ S b`, let `w` be isomorphic to `x` and let `d ⟶ c` make
`g r ⊗ n ⟶ c` universal.  Then the map `H b ⟶ t` given by the faces, for `J t = p x ⊗ q c`, has
invertible transpose. -/
theorem isIso_unit_comp_map_of_faces [ExactPairing n n'] {S : B₀ ⥤ C}
    (u : S ≅ (Functor.const B₀).obj n)
    (I : ∀ z, J.obj (H.obj z) ≅ p.obj (E.obj z) ⊗ q.obj (S.obj z))
    (hI : ∀ {z z'} (h : z ⟶ z'), J.map (H.map h) ≫ (I z').hom =
      (I z).hom ≫ (p.map (E.map h) ⊗ₘ q.map (S.map h)))
    {x w a : B} {c d a' : C} {b : B₀} {t : T₀} {r : A} (i : f.obj r ≅ a) (i' : g.obj r ≅ a')
    (η : p.obj a ⟶ q.obj a') (hη : p.map i.hom ≫ η = e.app r ≫ q.map i'.hom)
    (αB : E.obj b ≅ w ⊗ a) (αC : d ≅ a' ⊗ S.obj b) (εB : w ⟶ x) [IsIso εB] (εC : d ⟶ c)
    (h₀ : ∀ V, Function.Bijective fun z : V ⟶ r =>
      g.map z ▷ n ≫ i'.hom ▷ n ≫ a' ◁ u.inv.app b ≫ αC.inv ≫ εC)
    [IsIso (exchangeMap adjg adjp e (c ⊗ n'))]
    [IsIso (adjp.projectionMap x (q.obj (c ⊗ n')))]
    (ψ : J.obj t ≅ p.obj x ⊗ q.obj c) (θ : H.obj b ⟶ t)
    (hθ : J.map θ ≫ ψ.hom = (I b).hom ≫ (p.map αB.hom ≫ δ p w a) ▷ q.obj (S.obj b) ≫
      (α_ _ _ _).hom ≫
        (p.map εB ⊗ₘ (η ▷ q.obj (S.obj b) ≫ μ q a' (S.obj b) ≫ q.map αC.inv ≫ q.map εC))) :
    IsIso (adj.unit.app b ≫ K.map θ) := by
  refine isIso_unit_comp_map_of_pairing (n' := n') adjg adjp e adj
    (i'.hom ▷ n ≫ a' ◁ u.inv.app b ≫ αC.inv ≫ εC) h₀
    (NatIso.ofComponents (fun z => I z ≪≫ whiskerLeftIso _ (q.mapIso (u.app z))) fun {z z'} h => ?_)
    (αB ≪≫ (asIso εB ⊗ᵢ i.symm)) ψ θ ?_
  · dsimp
    rw [reassoc_of% (hI h), Category.assoc]
    refine congrArg (_ ≫ ·) ?_
    have hu : S.map h ≫ u.hom.app z' = u.hom.app z := by simp
    simp only [whiskerLeftIso_hom, Functor.mapIso_hom, Iso.app_hom, ← id_tensorHom,
      ← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id, Category.id_comp,
      ← Functor.map_comp]
    rw [hu]
  · refine hθ.trans ?_
    have hi : p.map i.inv ≫ e.app r ≫ q.map i'.hom = η := by
      rw [← hη, ← Category.assoc, ← Functor.map_comp, i.inv_hom_id, Functor.map_id,
        Category.id_comp]
    dsimp
    simp only [Category.assoc, Functor.map_comp, comp_whiskerRight, whiskerLeftIso_hom,
      Functor.mapIso_hom, Iso.app_hom, tensorIso_hom, Iso.symm_hom, asIso_hom]
    refine congrArg (_ ≫ ·) ?_
    rw [whisker_exchange_assoc]
    refine congrArg (_ ≫ ·) ?_
    rw [← comp_whiskerRight_assoc (p.map (εB ⊗ₘ i.inv)), ← δ_natural, comp_whiskerRight_assoc,
      whisker_exchange_assoc]
    refine congrArg (_ ≫ ·) ?_
    simp only [← id_tensorHom, ← tensorHom_id, tensorHom_comp_tensorHom_assoc,
      Category.comp_id, associator_naturality_assoc, tensorHom_comp_tensorHom]
    rw [← id_tensorHom_id, associator_naturality_assoc, tensorHom_comp_tensorHom,
      Category.id_comp]
    refine congrArg (_ ≫ ·) (congrArg (p.map εB ⊗ₘ ·) ?_)
    rw [← μ_natural_assoc, ← μ_natural_assoc, tensorHom_comp_tensorHom_assoc,
      tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc]
    simp only [Functor.map_id, Category.comp_id, Category.id_comp, ← Functor.map_comp,
      Iso.hom_inv_id_app, Category.assoc, hi]

end CategoryTheory.Adjunction
