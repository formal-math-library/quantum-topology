import Canon.DerivedGeometry.Ran
import Canon.Lemmas.DerivedGeometry.ToDeRham
import Canon.Lemmas.InfinityCat.CoreflectionFibre

/-!
# A de Rham prestack of a functor of sets is its own de Rham prestack

The map `A → (π₀ A)_red` is an isomorphism on the reduced quotients of `π₀`.  So for a functor of
sets `F` the natural map from the de Rham prestack of `F` to its de Rham prestack is an
isomorphism.

## Main results

* `DerivedGeometry.elements_chain_ext`
* `DerivedGeometry.Prestack.isIso_toDeRham`
-/

universe u

open CategoryTheory Limits Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet
  InfinityCat

noncomputable section

namespace DerivedGeometry

/-- Chains of elements with the same chain of objects and the same first element are equal. -/
theorem elements_chain_ext {B : Type (u + 1)} [Category.{u} B] {F : B ⥤ Type u} {n : ℕ}
    {x y : ComposableArrows F.Elements n}
    (h : x ⋙ CategoryOfElements.π F = y ⋙ CategoryOfElements.π F)
    (h₀ : x.obj 0 = y.obj 0) : x = y := by
  have key : ∀ {a a' b b' : F.Elements} (g : a ⟶ b) (g' : a' ⟶ b') (ha : a = a')
      (hb : b.1 = b'.1), g.1 = eqToHom (congrArg Sigma.fst ha) ≫ g'.1 ≫ eqToHom hb.symm →
      b = b' := by
    rintro a a' ⟨b, s⟩ ⟨b', s'⟩ g g' rfl hb he
    dsimp at hb
    subst hb
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at he
    exact congrArg (Sigma.mk b) (g.2.symm.trans ((congrArg (fun φ => F.map φ a.2) he).trans g'.2))
  refine CategoryTheory.Functor.ext (fun i => key (x.map (homOfLE (Fin.zero_le i)))
    (y.map (homOfLE (Fin.zero_le i))) h₀ (Functor.congr_obj h i)
    (Functor.congr_hom h (homOfLE (Fin.zero_le i)))) fun i j g => ?_
  apply (CategoryOfElements.π F).map_injective
  simp only [Functor.map_comp, eqToHom_map]
  exact Functor.congr_hom h g

variable {k : Type u} [CommRing k]

/-- A surjection with the nilradical as kernel is an isomorphism of reduced quotients. -/
theorem isIso_nilradicalReduction_map {A B : CommAlgCat.{u} k} {f : A ⟶ B}
    (hs : Function.Surjective f.hom) (hk : RingHom.ker f.hom = nilradical A) :
    IsIso ((CommAlgCat.nilradicalReduction k).map f) := by
  refine (ConcreteCategory.isIso_iff_bijective _).2 ⟨?_, ?_⟩
  · refine (injective_iff_map_eq_zero' (((CommAlgCat.nilradicalReduction k).map f).hom)).2 ?_
    intro x
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    refine ⟨fun h => ?_, fun h => by rw [h, map_zero]⟩
    have h' : IsNilpotent (f.hom x) := mem_nilradical.1 (Ideal.Quotient.eq_zero_iff_mem.1 h)
    obtain ⟨n, hn⟩ := h'
    have : x ^ n ∈ nilradical A := hk ▸ RingHom.mem_ker.2 ((map_pow f.hom x n).trans hn)
    obtain ⟨m, hm⟩ := mem_nilradical.1 this
    exact Ideal.Quotient.eq_zero_iff_mem.2 (mem_nilradical.2 ⟨n * m, by rwa [pow_mul]⟩)
  · intro y
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨x, rfl⟩ := hs y
    exact ⟨Ideal.Quotient.mk _ x, rfl⟩

variable {F : CommAlgCat.{u} k ⥤ Type u}

/-- Morphisms of elements over one isomorphism with one target have one source. -/
theorem elements_hom_source_eq {a a' b b' : F.Elements} (g : a ⟶ b) (g' : a' ⟶ b')
    (hb : b = b') (ha : a.1 = a'.1) [IsIso g'.1]
    (he : g.1 = eqToHom ha ≫ g'.1 ≫ eqToHom (congrArg Sigma.fst hb).symm) : a = a' := by
  obtain ⟨a, s⟩ := a
  obtain ⟨a', s'⟩ := a'
  dsimp at ha
  subst hb ha
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at he
  refine congrArg (Sigma.mk a) (((F.mapIso (asIso g'.1)).toEquiv).injective ?_)
  exact ((congrArg (fun φ => F.map φ s) he).symm.trans g.2).trans g'.2.symm

/-- Arrows of elements over one isomorphism with one end have one start. -/
theorem elements_arrow_obj_zero_eq {e e' : ComposableArrows F.Elements 1}
    (h : e ⋙ CategoryOfElements.π F = e' ⋙ CategoryOfElements.π F)
    [IsIso ((e' ⋙ CategoryOfElements.π F).map (homOfLE (Fin.zero_le (1 : Fin 2))))]
    (h₁ : e.obj 1 = e'.obj 1) : e.obj 0 = e'.obj 0 :=
  have : IsIso (e'.map (homOfLE (Fin.zero_le (1 : Fin 2)))).1 :=
    ‹IsIso ((e' ⋙ CategoryOfElements.π F).map (homOfLE (Fin.zero_le (1 : Fin 2))))›
  elements_hom_source_eq (e.map (homOfLE (Fin.zero_le 1))) (e'.map (homOfLE (Fin.zero_le 1))) h₁
    (Functor.congr_obj h 0) (Functor.congr_hom h (homOfLE (Fin.zero_le 1)))

section Lift

variable {S : SSet.{u + 1}} {r : S ⟶ nerve (CommAlgCat.{u} k)}
  {H : (fibreProduct (nerveMap (CategoryOfElements.π F)) r : SSet.{u + 1}) ⊗ Δ[1] ⟶
    fibreProduct (nerveMap (CategoryOfElements.π F)) r}
  {θ : S ⊗ Δ[1] ⟶ S}

/-- The chain of algebras of a pair. -/
theorem pair_chain {n : SimplexCategoryᵒᵖ}
    (z : (fibreProduct (nerveMap (CategoryOfElements.π F)) r : SSet.{u + 1}).obj n) :
    (z.1.1 : ComposableArrows F.Elements n.unop.len) ⋙ CategoryOfElements.π F =
      r.app n z.1.2 :=
  z.2

/-- Pairs over one simplex of `S` with one first element are equal. -/
theorem pair_ext {n : SimplexCategoryᵒᵖ}
    {z z' : (fibreProduct (nerveMap (CategoryOfElements.π F)) r : SSet.{u + 1}).obj n}
    (h : z.1.2 = z'.1.2)
    (h₀ : (z.1.1 : ComposableArrows F.Elements n.unop.len).obj 0 =
      (z'.1.1 : ComposableArrows F.Elements n.unop.len).obj 0) : z = z' :=
  Subtype.ext (Prod.ext (elements_chain_ext
    ((pair_chain z).trans ((congrArg (r.app n) h).trans (pair_chain z').symm)) h₀) h)

variable (hH : H ≫ (fibreProduct _ r).ι ≫ snd _ _ =
  ((fibreProduct _ r).ι ≫ snd _ _) ▷ Δ[1] ≫ θ) (H₀ : ι₀ ≫ H = 𝟙 _)
  (A : S _⦋0⦌)
  [hA : IsIso ((r.app _ (SSet.yonedaEquiv (lift (SSet.const A) (𝟙 Δ[1]) ≫ θ)) :
    ComposableArrows (CommAlgCat.{u} k) 1).map (homOfLE (Fin.zero_le (1 : Fin 2))))]

include hH H₀ in
omit hA in
/-- The edge of a homotopy at a pair over `A`, with its ends and its image in `S`. -/
theorem exists_pair_edge
    (z : (fibreProduct (nerveMap (CategoryOfElements.π F)) r : SSet.{u + 1}) _⦋0⦌)
    (hz : z.1.2 = A) :
    ∃ e : ComposableArrows F.Elements 1,
      e ⋙ CategoryOfElements.π F =
        r.app _ (SSet.yonedaEquiv (lift (SSet.const A) (𝟙 Δ[1]) ≫ θ)) ∧
      e.obj 0 = (z.1.1 : ComposableArrows F.Elements 0).obj 0 ∧
      e.obj 1 = (((ι₁ ≫ H).app _ z).1.1 : ComposableArrows F.Elements 0).obj 0 := by
  let c := SSet.yonedaEquiv (lift (SSet.const z) (𝟙 Δ[1]) ≫ H)
  have hc : c.1.2 = SSet.yonedaEquiv (lift (SSet.const A) (𝟙 Δ[1]) ≫ θ) := by
    have e : ((lift (SSet.const z) (𝟙 Δ[1]) ≫ H) ≫ (fibreProduct _ r).ι ≫ snd _ _) =
        lift (SSet.const A) (𝟙 Δ[1]) ≫ θ := by
      rw [Category.assoc, hH, lift_whiskerRight_assoc, SSet.const_comp]
      exact congrArg (fun a => lift (SSet.const a) (𝟙 Δ[1]) ≫ θ) hz
    exact (SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv e)
  have h₀ : (fibreProduct (nerveMap (CategoryOfElements.π F)) r : SSet.{u + 1}).δ 1 c = z := by
    refine (δ_yonedaEquiv_eq_app _ 1).trans
      (Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app H₀ (op ⦋0⦌)) z))
    refine congrArg (H.app _) (Prod.ext ?_ ?_)
    · exact SSet.const_app_vertex (Z := Δ[1]) z _
    · exact SSet.stdSimplex.ext _ _ fun _ => rfl
  have h₁ : (fibreProduct (nerveMap (CategoryOfElements.π F)) r : SSet.{u + 1}).δ 0 c =
      (ι₁ ≫ H).app _ z := by
    refine (δ_yonedaEquiv_eq_app _ 0).trans ?_
    refine congrArg (H.app _) (Prod.ext ?_ ?_)
    · exact SSet.const_app_vertex (Z := Δ[1]) z _
    · exact SSet.stdSimplex.ext _ _ fun _ => rfl
  refine ⟨c.1.1, (pair_chain c).trans (congrArg (r.app _) hc), ?_, ?_⟩
  · exact congrArg (fun y : (fibreProduct (nerveMap (CategoryOfElements.π F)) r :
      SSet.{u + 1}) _⦋0⦌ => (y.1.1 : ComposableArrows F.Elements 0).obj 0) h₀
  · exact congrArg (fun y : (fibreProduct (nerveMap (CategoryOfElements.π F)) r :
      SSet.{u + 1}) _⦋0⦌ => (y.1.1 : ComposableArrows F.Elements 0).obj 0) h₁

omit hA in
/-- The vertex of a constant simplex. -/
theorem map_zero_const (n : SimplexCategoryᵒᵖ) :
    S.map (⦋0⦌.const n.unop 0).op (S.map (n.unop.const ⦋0⦌ 0).op A) = A := by
  rw [← Functor.map_comp_apply, ← op_comp, show (⦋0⦌.const n.unop 0) ≫ n.unop.const ⦋0⦌ 0 = 𝟙 _ from
    Subsingleton.elim _ _, op_id, Functor.map_id_apply]

include hH H₀ hA in
/-- The end of the homotopy is injective on the pairs over `A`. -/
theorem pair_end_injective {n : SimplexCategoryᵒᵖ}
    {z z' : (fibreProduct (nerveMap (CategoryOfElements.π F)) r : SSet.{u + 1}).obj n}
    (hz : z.1.2 = S.map (n.unop.const ⦋0⦌ 0).op A)
    (hz' : z'.1.2 = S.map (n.unop.const ⦋0⦌ 0).op A)
    (h : (ι₁ ≫ H).app n z = (ι₁ ≫ H).app n z') : z = z' := by
  let v := (⦋0⦌.const n.unop 0).op
  obtain ⟨e, hc, he₀, he₁⟩ := exists_pair_edge hH H₀ A
    ((fibreProduct (nerveMap (CategoryOfElements.π F)) r : SSet.{u + 1}).map v z)
    ((congrArg (S.map v) hz).trans (map_zero_const A n))
  obtain ⟨e', hc', he₀', he₁'⟩ := exists_pair_edge hH H₀ A
    ((fibreProduct (nerveMap (CategoryOfElements.π F)) r : SSet.{u + 1}).map v z')
    ((congrArg (S.map v) hz').trans (map_zero_const A n))
  have : IsIso ((e' ⋙ CategoryOfElements.π F).map (homOfLE (Fin.zero_le (1 : Fin 2)))) := by
    rw [hc']
    exact hA
  refine pair_ext (hz.trans hz'.symm) ?_
  refine he₀.symm.trans ((elements_arrow_obj_zero_eq (hc.trans hc'.symm) ?_).trans he₀')
  rw [he₁, he₁', NatTrans.naturality_apply, NatTrans.naturality_apply, h]

include hH H₀ hA in
/-- Every pair over the end of `θ` at `A` is the end of the homotopy at a pair over `A`. -/
theorem exists_pair_end (θ₀ : ι₀ ≫ θ = 𝟙 S) {n : SimplexCategoryᵒᵖ}
    (w : (fibreProduct (nerveMap (CategoryOfElements.π F)) r : SSet.{u + 1}).obj n)
    (hw : w.1.2 = S.map (n.unop.const ⦋0⦌ 0).op ((ι₁ ≫ θ).app _ A)) :
    ∃ z : (fibreProduct (nerveMap (CategoryOfElements.π F)) r : SSet.{u + 1}).obj n,
      z.1.2 = S.map (n.unop.const ⦋0⦌ 0).op A ∧ (ι₁ ≫ H).app n z = w := by
  let E := SSet.yonedaEquiv (lift (SSet.const A) (𝟙 Δ[1]) ≫ θ)
  let P : ComposableArrows (CommAlgCat.{u} k) 1 := r.app _ E
  let v := (⦋0⦌.const n.unop 0).op
  let x : F.Elements := (w.1.1 : ComposableArrows F.Elements n.unop.len).obj 0
  have hE₁ : S.δ 0 E = (ι₁ ≫ θ).app _ A := by
    refine (δ_yonedaEquiv_eq_app _ 0).trans ?_
    refine congrArg (θ.app _) (Prod.ext ?_ ?_)
    · exact SSet.const_app_vertex (Z := Δ[1]) A _
    · exact SSet.stdSimplex.ext _ _ fun _ => rfl
  have hx : x.1 = P.obj 1 := by
    have h := congrArg (fun c : ComposableArrows (CommAlgCat.{u} k) 0 => c.obj 0)
      ((pair_chain ((fibreProduct (nerveMap (CategoryOfElements.π F)) r :
        SSet.{u + 1}).map v w)).trans (congrArg (r.app _) ((congrArg (S.map v) hw).trans
          ((map_zero_const _ n).trans hE₁.symm))))
    exact h.trans (congrArg (fun c : ComposableArrows (CommAlgCat.{u} k) 0 => c.obj 0)
      (NatTrans.naturality_apply r (SimplexCategory.δ (0 : Fin 2)).op E))
  let g : P.obj 0 ⟶ P.obj 1 := P.map (homOfLE (Fin.zero_le 1))
  have : IsIso g := hA
  let y : F.Elements := ⟨P.obj 0, F.map (eqToHom hx ≫ inv g) x.2⟩
  let m : y ⟶ x := ⟨g ≫ eqToHom hx.symm, by simp [y, ← Functor.map_comp_apply]⟩
  have hd : ComposableArrows.mk₁ m ⋙ CategoryOfElements.π F = P :=
    ComposableArrows.ext₁ rfl hx (by
      exact (Category.id_comp _).symm)
  have hA₀ : S.δ 1 E = A := by
    refine (δ_yonedaEquiv_eq_app _ 1).trans ?_
    refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app θ₀ (op ⦋0⦌)) A)
    refine congrArg (θ.app _) (Prod.ext ?_ ?_)
    · exact SSet.const_app_vertex (Z := Δ[1]) A _
    · exact SSet.stdSimplex.ext _ _ fun _ => rfl
  let z₀ : (fibreProduct (nerveMap (CategoryOfElements.π F)) r : SSet.{u + 1}) _⦋0⦌ :=
    ⟨(nerveEquiv.symm y, A), by
      change (nerveMap _).app _ _ = r.app _ A
      rw [← hA₀]
      refine Eq.trans ?_ (NatTrans.naturality_apply r (SimplexCategory.δ (1 : Fin 2)).op E).symm
      exact ComposableArrows.ext₀ rfl⟩
  obtain ⟨e, hc, he₀, he₁⟩ := exists_pair_edge hH H₀ A z₀ rfl
  have he : e = ComposableArrows.mk₁ m := elements_chain_ext (hc.trans hd.symm) he₀
  refine ⟨(fibreProduct (nerveMap (CategoryOfElements.π F)) r : SSet.{u + 1}).map
    (n.unop.const ⦋0⦌ 0).op z₀, rfl, ?_⟩
  rw [NatTrans.naturality_apply]
  refine pair_ext ?_ ?_
  · refine Eq.trans ?_ hw.symm
    refine congrArg (S.map _) ?_
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app (show (ι₁ ≫ H) ≫
      (fibreProduct _ r).ι ≫ snd _ _ = ((fibreProduct _ r).ι ≫ snd _ _) ≫ ι₁ ≫ θ by
        rw [Category.assoc, hH, ι₁_comp_assoc]) (op ⦋0⦌)) z₀).trans ?_
    rfl
  · exact he₁.symm.trans (congrArg (fun c : ComposableArrows F.Elements 1 => c.obj 1) he)

end Lift

namespace Prestack

/-- The chain of elements over a chain of algebras with a given first element. -/
theorem exists_elements_chain {n : ℕ} (P : ComposableArrows (CommAlgCat.{u} k) n) (x : F.Elements)
    (hx : x.1 = P.obj 0) :
    ∃ c : ComposableArrows F.Elements n, c ⋙ CategoryOfElements.π F = P ∧ c.obj 0 = x := by
  obtain ⟨R, t⟩ := x
  dsimp only at hx
  subst hx
  refine ⟨{ obj := fun i => ⟨P.obj i, F.map (P.map (homOfLE (Fin.zero_le i))) t⟩
            map := fun {i j} f => ⟨P.map f, by
              exact (Functor.map_comp_apply F _ _ t).symm.trans
                (congrArg (fun g => F.map g t) (P.map_comp _ f).symm)⟩
            map_id := fun i => Subtype.ext (P.map_id i)
            map_comp := fun f g => Subtype.ext (P.map_comp f g) }, rfl, ?_⟩
  refine Sigma.ext rfl (heq_of_eq ?_)
  change F.map (P.map (homOfLE (Fin.zero_le (0 : Fin (n + 1))))) t = t
  rw [Subsingleton.elim (homOfLE (Fin.zero_le (0 : Fin (n + 1)))) (𝟙 _), P.map_id,
    Functor.map_id_apply]

variable (F) in
/-- The natural map of the de Rham prestack of a functor of sets to its de Rham prestack is an
isomorphism of prestacks. -/
theorem isIso_toDeRham {η : deRhamOfFunctor.obj F ⟶ deRham (deRhamOfFunctor.obj F)}
    (hη : IsToDeRham η) : IsIso η := by
  obtain ⟨θ, ⟨θ₀, θ₁, hθ⟩, H, hH, H₀, H₁⟩ := hη
  have hA : ∀ A : (animatedAlgebras k : SSet.{u + 1}) _⦋0⦌,
      IsIso (((animatedAlgebras.reducedPiZero k).app _
        (SSet.yonedaEquiv (lift (SSet.const A) (𝟙 Δ[1]) ≫ θ)) :
          ComposableArrows (CommAlgCat.{u} k) 1).map (homOfLE (Fin.zero_le (1 : Fin 2)))) :=
    fun A => isIso_nilradicalReduction_map (hθ A).1 (hθ A).2
  let Y := deRhamOfFunctor.obj F
  have hM : ∀ n (y : Y.points.obj n), ((Hom.points η).app n y).1.1 = (ι₁ ≫ H).app n y := by
    intro n y
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app H₁ n) y
    exact h.symm
  have hbase : ∀ n (y : Y.points.obj n), ((Hom.points η).app n y).1.2 = y.1.2 := by
    intro n y
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app (Hom.points_proj η) n) y
    exact h
  have hvert : ∀ A : (animatedAlgebras k : SSet.{u + 1}) _⦋0⦌,
      A = (animatedAlgebras k).map ((op ⦋0⦌ : SimplexCategoryᵒᵖ).unop.const ⦋0⦌ 0).op A :=
    fun A => (map_zero_const A (op ⦋0⦌)).symm.trans (congrArg _ (by
      rw [show (op ⦋0⦌ : SimplexCategoryᵒᵖ).unop.const ⦋0⦌ 0 = 𝟙 _ from Subsingleton.elim _ _,
        op_id, Functor.map_id_apply]))
  have : ∀ n, IsIso ((Hom.points η).app n) := fun n => (isIso_iff_bijective _).2 <| by
    let v := (⦋0⦌.const n.unop 0).op
    refine ⟨fun z z' h => ?_, fun d => ?_⟩
    · have hs : z.1.2 = z'.1.2 := by
        rw [← hbase n z, ← hbase n z', h]
      let A := (animatedAlgebras k).map v z.1.2
      have := hA A
      have hv : (ι₁ ≫ H).app _ (Y.points.map v z) = (ι₁ ≫ H).app _ (Y.points.map v z') := by
        rw [NatTrans.naturality_apply, NatTrans.naturality_apply, ← hM n z, ← hM n z', h]
      have e : Y.points.map v z = Y.points.map v z' := by
        refine pair_end_injective hH H₀ A ?_ ?_ hv
        · exact hvert _
        · exact (congrArg ((animatedAlgebras k).map v) hs.symm).trans (hvert _)
      refine pair_ext hs ?_
      exact congrArg (fun y : Y.points.obj (op ⦋0⦌) =>
        (y.1.1 : ComposableArrows F.Elements 0).obj 0) e
    · let s : (animatedAlgebras k : SSet.{u + 1}).obj n := d.1.2
      let A := (animatedAlgebras k).map v s
      have := hA A
      let d₀ : Y.points.obj n := d.1.1
      have hd₀ : d₀.1.2 = (animatedAlgebras.reducedPoints k).app n s := d.2
      have hd : (Y.points.map v d₀).1.2 = (ι₁ ≫ θ).app _ A := by
        rw [θ₁, NatTrans.naturality_apply]
        exact congrArg ((animatedAlgebras k).map v) hd₀
      obtain ⟨z₀, hz₀, hz⟩ := exists_pair_end hH H₀ A θ₀ (Y.points.map v d₀)
        (hd.trans (hvert _))
      have hA₀ : z₀.1.2 = A := hz₀.trans (hvert A).symm
      let P : ComposableArrows (CommAlgCat.{u} k) n.unop.len :=
        (animatedAlgebras.reducedPiZero k).app n s
      have hP : ((z₀.1.1 : ComposableArrows F.Elements 0).obj 0).1 = P.obj 0 := by
        have h₁ := congrArg (fun p : ComposableArrows (CommAlgCat.{u} k) 0 => p.obj 0)
          ((pair_chain z₀).trans (congrArg ((animatedAlgebras.reducedPiZero k).app _) hA₀))
        have h₂ := congrArg (fun p : ComposableArrows (CommAlgCat.{u} k) 0 => p.obj 0)
          (NatTrans.naturality_apply (animatedAlgebras.reducedPiZero k) v s)
        exact h₁.trans h₂
      obtain ⟨c, hc, hc₀⟩ := exists_elements_chain (F := F) P _ hP
      let z : Y.points.obj n := ⟨(c, s), hc⟩
      have hv : Y.points.map v z = z₀ := pair_ext hA₀.symm hc₀
      have hend : Y.points.map v ((ι₁ ≫ H).app n z) = Y.points.map v d₀ := by
        rw [← NatTrans.naturality_apply, hv]
        exact hz
      have hH₁ : ((ι₁ ≫ H).app n z).1.2 = (animatedAlgebras.reducedPoints k).app n s := by
        rw [← hM n z]
        exact ((Hom.points η).app n z).2.trans
          (congrArg ((animatedAlgebras.reducedPoints k).app n) (hbase n z))
      refine ⟨z, Subtype.ext (Prod.ext ((hM n z).trans (pair_ext ?_ ?_)) (hbase n z))⟩
      · exact hH₁.trans hd₀.symm
      · exact congrArg (fun y : Y.points.obj (op ⦋0⦌) =>
          (y.1.1 : ComposableArrows F.Elements 0).obj 0) hend
  have : IsIso (Hom.points η) := NatIso.isIso_of_isIso_app _
  have : IsIso ((ObjectProperty.ι _ ⋙ Over.forget (animatedAlgebras k)).map η) := this
  exact isIso_of_reflects_iso η (ObjectProperty.ι _ ⋙ Over.forget (animatedAlgebras k))

end Prestack

end DerivedGeometry
