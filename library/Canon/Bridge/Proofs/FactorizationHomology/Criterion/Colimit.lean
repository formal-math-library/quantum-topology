/-
Universal cocones give colimit cocones in the simplicial set of locally presentable linear
categories.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Criterion.Fill
import Canon.Bridge.Proofs.FactorizationHomology.Criterion.Extend
import Canon.InfinityCat.Colimit
import Canon.Lemmas.InfinityCat.SliceLifting

/-!
# Colimit cocones from universal cocones

* `FactorizationHomology.Bridge.CellMap.cocone`: the cocone of data on `K ⊗ Δ[1]` that are
  constant at the upper end;
* `CellMap.exists_const`: a cocone in the part over the one-point set is constant there;
* `isColimitCocone_of_isUniversal`: if the cocone of a map is universal, the map is a colimit
  cocone.
-/

universe w

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
open InfinityCat

noncomputable section

namespace FactorizationHomology.Bridge

open PrTensor PrTensor.PrOp.Fam

variable {k : Type w} [CommRing k] {K L W X : SSet.{w + 2}}

/-- The data between the ends, read between other names of the ends. -/
def Transf.cast {D D' : Fin 2 → CellMap k X} (h : D = D') (τ : Transf D) : Transf D' :=
  h ▸ τ

theorem Transf.app_cast {D D' : Fin 2 → CellMap k X} (h : D = D') (τ : Transf D) (a : X _⦋0⦌) :
    (τ.cast h).app a ≍ τ.app a := by
  subst h
  rfl

theorem Transf.nat_cast {D D' : Fin 2 → CellMap k X} (h : D = D') (τ : Transf D) {a b : X _⦋0⦌}
    (e : SSet.Edge a b) : (τ.cast h).nat e ≍ τ.nat e := by
  subst h
  rfl

theorem Transf.cast_heq {D D' : Fin 2 → CellMap k X} (h : D = D') (τ : Transf D) :
    τ.cast h ≍ τ := by
  subst h
  rfl

theorem Transf.isUnary_cast {D D' : Fin 2 → CellMap k X} (h : D = D') (τ : Transf D)
    (hτ : ∀ a, IsUnaryHom (τ.app a)) (a : X _⦋0⦌) : IsUnaryHom ((τ.cast h).app a) := by
  subst h
  exact hτ a

theorem CoconeFamily.transf_heq {P : CellMap k K} {V V' : CellMap k W} (h : V = V')
    {D : CoconeFamily P V} {D' : CoconeFamily P V'} (hD : D ≍ D') : D.transf ≍ D'.transf := by
  subst h
  rw [eq_of_heq hD]

/-- Universality only depends on the morphisms and isomorphisms of a cocone. -/
theorem EdgeCocone.IsUniversal.of_heq {D : CellMap k K} {E E' : PrOp.Fam.{w} k} (hE : E = E')
    {G : EdgeCocone D E} {G' : EdgeCocone D E'} (hl : ∀ a, G.leg a ≍ G'.leg a)
    (hc : ∀ {a b : K _⦋0⦌} (e : SSet.Edge a b), G.cell e ≍ G'.cell e) (h : G.IsUniversal) :
    G'.IsUniversal := by
  subst hE
  obtain ⟨leg, _, cell, _⟩ := G
  obtain ⟨leg', _, cell', _⟩ := G'
  obtain rfl : leg = leg' := funext fun a => eq_of_heq (hl a)
  obtain rfl : @cell = @cell' := by
    funext a b e
    exact eq_of_heq (hc e)
  exact h

namespace CellMap

theorem map_heq (D : CellMap k X) {a b : X _⦋0⦌} {e e' : SSet.Edge a b}
    (h : e.edge = e'.edge) : D.map e ≍ D.map e' := by
  rw [SSet.Edge.ext h]

theorem cell_heq (D : CellMap k X) {a b c : X _⦋0⦌} {e₀₁ f₀₁ : SSet.Edge a b}
    {e₁₂ f₁₂ : SSet.Edge b c} {e₀₂ f₀₂ : SSet.Edge a c}
    (t : SSet.Edge.CompStruct e₀₁ e₁₂ e₀₂) (s : SSet.Edge.CompStruct f₀₁ f₁₂ f₀₂)
    (h : t.simplex = s.simplex) : D.cell t ≍ D.cell s := by
  obtain rfl : e₀₁ = f₀₁ := SSet.Edge.ext (t.d₂.symm.trans ((congrArg _ h).trans s.d₂))
  obtain rfl : e₁₂ = f₁₂ := SSet.Edge.ext (t.d₀.symm.trans ((congrArg _ h).trans s.d₀))
  obtain rfl : e₀₂ = f₀₂ := SSet.Edge.ext (t.d₁.symm.trans ((congrArg _ h).trans s.d₁))
  rw [SSet.Edge.CompStruct.ext h]

theorem inv_comp_heq {A B : PrOp.Fam.{w} k} {f f' g g' h h' : A ⟶ B} (hf : f = f') (hg : g = g')
    (hh : h = h') {a : f ⟶ g} {a' : f' ⟶ g'} {b : f ⟶ h} {b' : f' ⟶ h'} (ha : a ≍ a')
    (hb : b ≍ b') : Groupoid.inv a ≫ b ≍ Groupoid.inv a' ≫ b' := by
  subst hf hg hh
  rw [eq_of_heq ha, eq_of_heq hb]

theorem slant_map (f : L ⟶ K) {a b : L _⦋0⦌} (e : SSet.Edge a b) :
    ((slant e).map (f ▷ Δ[1])).edge = (slant (e.map f)).edge :=
  rfl

theorem slant_id_map (f : L ⟶ K) (a : L _⦋0⦌) :
    ((slant (SSet.Edge.id a)).map (f ▷ Δ[1])).edge = (slant (SSet.Edge.id (f.app _ a))).edge :=
  Prod.ext (congrArg SSet.Edge.edge (SSet.Edge.map_id a f)) rfl

theorem cylTri_map_heq (G : CellMap k (K ⊗ Δ[1])) (f : L ⟶ K) {a b c : L _⦋0⦌}
    {e₀₁ : SSet.Edge a b} {e₁₂ : SSet.Edge b c} {e₀₂ : SSet.Edge a c}
    (t : SSet.Edge.CompStruct e₀₁ e₁₂ e₀₂) {d₀₁ : SSet.Edge (f.app _ a) (f.app _ b)}
    {d₁₂ : SSet.Edge (f.app _ b) (f.app _ c)} {d₀₂ : SSet.Edge (f.app _ a) (f.app _ c)}
    (s : SSet.Edge.CompStruct d₀₁ d₁₂ d₀₂) (hs : f.app (op ⦋2⦌) t.simplex = s.simplex)
    {ε₀ ε₁ ε₂ : Fin 2} (h : ε₀ ≤ ε₁) (h' : ε₁ ≤ ε₂) :
    (G.comap (f ▷ Δ[1])).cell (cylTri t h h') ≍ G.cell (cylTri s h h') :=
  G.cell_heq ((cylTri t h h').map (f ▷ Δ[1])) (cylTri s h h') (Prod.ext hs rfl)

/-- The data between the ends of restricted data are the restricted data between the ends. -/
theorem transf_comap (G : CellMap k (K ⊗ Δ[1])) (f : L ⟶ K) :
    (G.comap (f ▷ Δ[1])).transf ≍ G.transf.comap f := by
  refine Transf.heq_of_app (funext fun ε => CellMap.ext_of_tri fun _ => rfl)
    (fun a => G.map_heq (slant_id_map f a)) fun {a b} e => ?_
  refine inv_comp_heq (congrArg G.map (SSet.Edge.ext (slant_map f e))) ?_ ?_
    (cylTri_map_heq G f (SSet.Edge.CompStruct.idComp e) (SSet.Edge.CompStruct.idComp (e.map f))
      (SSet.σ_naturality_apply f 0 e.edge) _ _)
    (cylTri_map_heq G f (SSet.Edge.CompStruct.compId e) (SSet.Edge.CompStruct.compId (e.map f))
      (SSet.σ_naturality_apply f 1 e.edge) _ _)
  · exact congrArg₂ (· ≫ ·) (congrArg G.map (SSet.Edge.ext (slant_id_map f a))) rfl
  · exact congrArg₂ (· ≫ ·) rfl (congrArg G.map (SSet.Edge.ext (slant_id_map f b)))

theorem isUnary_transf {G : CellMap k (X ⊗ Δ[1])} (hG : G.IsUnary) (a : X _⦋0⦌) :
    IsUnaryHom (G.transf.app a) :=
  hG.index_map _

/-- The cocone of data on `K ⊗ Δ[1]` that are constant at the upper end. -/
def cocone (H : CellMap k (K ⊗ Δ[1])) (hH : H.IsUnary) {E : PrOp.Fam.{w} k}
    (h₁ : H.comap (endAt K 1) = constData K E) : EdgeCocone (H.comap (endAt K 0)) E :=
  EdgeCocone.ofTransf
    (H.transf.cast (show _ = ![H.comap (endAt K 0), constData K E] from
      funext fun ε => by rcases fin_two_cases ε with rfl | rfl <;> [rfl; exact h₁]))
    (Transf.isUnary_cast _ _ (isUnary_transf hH))

/-- Restriction to a point gives constant data. -/
theorem comap_const (D : CellMap k X) (x : X _⦋0⦌) :
    D.comap (SSet.const x : L ⟶ X) = constData L (D.obj x) := by
  refine ext_of_tri fun {a b c e₀₁ e₁₂ e₀₂} t => ?_
  refine (D.tri_congr (h := t.map (SSet.const x))
    (h' := SSet.Edge.CompStruct.idComp (SSet.Edge.id x)) ?_).trans ?_
  · change X.map _ x = X.map _ (X.map _ x)
    rw [← Functor.map_comp_apply]
    exact congrArg (fun q => X.map q x) (Quiver.Hom.unop_inj (Subsingleton.elim _ _))
  · refine OrderData.tri_mk_eq (D.map_id x) (D.map_id x) (D.map_id x) ?_
    rw [D.cell_idComp]
    exact (congrArg (_ ≫ ·) (eqToHom_trans _ _)).trans (eqToHom_trans _ _)

/-- A cocone in the part over the one-point set is constant at the upper end. -/
theorem exists_const (h : K ⊗ Δ[1] ⟶ (underlying (PrOp.proj.{w} k) : SSet.{w + 2}))
    {x : (underlying (PrOp.proj.{w} k) : SSet.{w + 2}) _⦋0⦌} (hx : SSet.ι₁ ≫ h = SSet.const x) :
    (ofHom (h ≫ (underlying (PrOp.proj k)).ι)).comap (endAt K 1) =
      constData K ((ofHom (underlying (PrOp.proj k)).ι).obj x) := by
  have e : endAt K 1 ≫ h = SSet.const x := hx
  rw [← ofHom_comp, ← Category.assoc, e, ofHom_comp]
  exact comap_const _ x

end CellMap

open CellMap

theorem Transf.app_heq {D D' : Fin 2 → CellMap k X} (h : D = D') {τ : Transf D}
    {τ' : Transf D'} (hτ : τ ≍ τ') (a : X _⦋0⦌) : τ.app a ≍ τ'.app a := by
  subst h
  rw [eq_of_heq hτ]

theorem Transf.nat_heq {D D' : Fin 2 → CellMap k X} (h : D = D') {τ : Transf D}
    {τ' : Transf D'} (hτ : τ ≍ τ') {a b : X _⦋0⦌} (e : SSet.Edge a b) :
    τ.nat e ≍ τ'.nat e := by
  subst h
  rw [eq_of_heq hτ]

theorem Transf.nat_edge_heq {D : Fin 2 → CellMap k X} (τ : Transf D) {a b a' b' : X _⦋0⦌}
    {e : SSet.Edge a b} {e' : SSet.Edge a' b'} (ha : a = a') (hb : b = b')
    (he : e.edge = e'.edge) : τ.nat e ≍ τ.nat e' := by
  subst ha hb
  rw [SSet.Edge.ext he]

/-- The inclusion over a vertex. -/
def atVertex (v : W _⦋0⦌) : K ⟶ K ⊗ W :=
  lift (𝟙 K) (SSet.const v)

/-- Data on a cylinder over a boundary that restrict to a universal cocone over the first vertex
extend to the simplex. -/
theorem exists_extend_cylinder {H : CellMap k (K ⊗ Δ[1])} (hH : H.IsUnary) {E : PrOp.Fam.{w} k}
    (h₁ : H.comap (endAt K 1) = constData K E) (hU : (H.cocone hH h₁).IsUniversal) {n : ℕ}
    {G : CellMap k ((K ⊗ ∂Δ[n + 1]) ⊗ Δ[1])} (hG : G.IsUnary)
    {V : CellMap k (∂Δ[n + 1] : SSet.{w + 2})} (hV : V.IsUnary)
    (e₀ : G.comap (endAt _ 0) = (H.comap (endAt K 0)).comap (fst K ∂Δ[n + 1]))
    (e₁ : G.comap (endAt _ 1) = V.comap (snd K ∂Δ[n + 1]))
    (hf : G.comap (atVertex (boundaryVertex n 0) ▷ Δ[1]) = H)
    (hV0 : V.obj (boundaryVertex n 0) = E) :
    ∃ (G' : CellMap k ((K ⊗ Δ[n + 1]) ⊗ Δ[1])) (V' : CellMap k (Δ[n + 1] : SSet.{w + 2})),
      G'.IsUnary ∧ V'.IsUnary ∧ V'.comap (∂Δ[n + 1]).ι = V ∧
      G'.comap ((K ◁ (∂Δ[n + 1]).ι) ▷ Δ[1]) = G ∧
      G'.comap (endAt _ 0) = (H.comap (endAt K 0)).comap (fst K Δ[n + 1]) ∧
      G'.comap (endAt _ 1) = V'.comap (snd K Δ[n + 1]) := by
  have hends : (fun ε => G.comap (endAt (K ⊗ ∂Δ[n + 1]) ε)) =
      ![(H.comap (endAt K 0)).comap (fst K ∂Δ[n + 1]), V.comap (snd K ∂Δ[n + 1])] :=
    funext fun ε => by rcases fin_two_cases ε with rfl | rfl <;> [exact e₀; exact e₁]
  let τ := G.transf.cast hends
  have hτ : ∀ a, IsUnaryHom (τ.app a) := Transf.isUnary_cast _ _ (isUnary_transf hG)
  have hU' : ((τ.family hτ).cone (boundaryVertex n 0)).IsUniversal := by
    have hc := Transf.cast_heq (τ := H.transf)
      (show (fun ε => H.comap (endAt K ε)) = ![H.comap (endAt K 0), constData K E] from
        funext fun ε => by rcases fin_two_cases ε with rfl | rfl <;> [rfl; exact h₁])
    have hrest : (G.transf.comap (atVertex (boundaryVertex n 0))) ≍ H.transf := by
      subst hf
      exact (G.transf_comap _).symm
    have hfam : (fun ε => (G.comap (endAt (K ⊗ ∂Δ[n + 1]) ε)).comap
        (atVertex (boundaryVertex n 0))) = fun ε => H.comap (endAt K ε) :=
      funext fun ε => (CellMap.ext_of_tri fun _ => rfl :
        _ = (G.comap (atVertex (boundaryVertex n 0) ▷ Δ[1])).comap (endAt K ε)).trans
          (congrArg (fun D => D.comap (endAt K ε)) hf)
    refine EdgeCocone.IsUniversal.of_heq hV0.symm (fun a => ?_) (fun {a b} e => ?_) hU
    · exact (Transf.app_cast _ _ a).trans ((Transf.app_heq hfam hrest a).symm.trans
        (Transf.app_cast hends G.transf _).symm)
    · refine (Transf.nat_cast _ _ e).trans ((Transf.nat_heq hfam hrest e).symm.trans ?_)
      refine HEq.trans ?_ (eqToHom_comp_heq _ _).symm
      exact HEq.trans (G.transf.nat_edge_heq rfl rfl rfl) (Transf.nat_cast hends G.transf _).symm
  obtain ⟨V', hV'u, hV', D', hD'⟩ :=
    CoconeFamily.exists_extension hV (τ.family hτ) (Equiv.apply_symm_apply _ _) hU'
  have hends' : ∀ ε, (![(H.comap (endAt K 0)).comap (fst K Δ[n + 1]),
      V'.comap (snd K Δ[n + 1])] ε).comap (K ◁ (∂Δ[n + 1]).ι) =
        G.comap (endAt (K ⊗ ∂Δ[n + 1]) ε) := fun ε => by
    rcases fin_two_cases ε with rfl | rfl
    · exact (CellMap.ext_of_tri fun _ => rfl : _ = (H.comap (endAt K 0)).comap
        (fst K ∂Δ[n + 1])).trans e₀.symm
    · exact ((CellMap.ext_of_tri fun _ => rfl : _ = (V'.comap (∂Δ[n + 1]).ι).comap
        (snd K ∂Δ[n + 1])).trans (congrArg
          (fun D : CellMap k (∂Δ[n + 1] : SSet.{w + 2}) => D.comap (snd K _)) hV')).trans e₁.symm
  obtain ⟨G', hG'u, hG', hG'e, -⟩ := exists_cylinder (K ◁ (∂Δ[n + 1]).ι)
    (fun v v' hv => Prod.ext (congrArg (fun q : (K ⊗ Δ[n + 1]).obj _ => q.1) hv :)
      (Subtype.ext (congrArg (fun q : (K ⊗ Δ[n + 1]).obj _ => q.2) hv :)))
    (fun v v' hv => Prod.ext (congrArg (fun q : (K ⊗ Δ[n + 1]).obj _ => q.1) hv :)
      (Subtype.ext (congrArg (fun q : (K ⊗ Δ[n + 1]).obj _ => q.2) hv :)))
    G (D := ![(H.comap (endAt K 0)).comap (fst K Δ[n + 1]), V'.comap (snd K Δ[n + 1])])
    (fun ε => by
      rcases fin_two_cases ε with rfl | rfl
      · exact (hH.comap _).comap _
      · exact hV'u.comap _)
    hends' D'.transf (fun a => (D'.cone a.2).isUnary_leg a.1)
    ((D'.transf_comap _).trans ((CoconeFamily.transf_heq hV' hD').trans
      ((heq_of_eq (τ.transf_family hτ)).trans (Transf.cast_heq hends G.transf))))
  exact ⟨G', V', hG'u, hV'u, hV', hG', hG'e 0, hG'e 1⟩

theorem atVertex_eq (n : ℕ) :
    (atVertex (boundaryVertex n 0) : K ⟶ K ⊗ ∂Δ[n + 1]) =
      lift (𝟙 K) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫
        (K ◁ (SSet.yonedaEquiv (n := ⦋0⦌)).symm (boundaryVertex n 0)) := by
  refine NatTrans.ext (funext fun d => ?_)
  refine ConcreteCategory.hom_ext _ _ fun a => ?_
  exact Prod.ext rfl rfl

/-- A map into a slice at the vertex over the first vertex. -/
theorem restrict_lift {C : SSet.{w + 2}} {h : K ⊗ Δ[1] ⟶ C} {x : C _⦋0⦌}
    (hx : SSet.ι₁ ≫ h = SSet.const x) {n : ℕ} {G : (K ⊗ ∂Δ[n + 1]) ⊗ Δ[1] ⟶ C}
    {v : (∂Δ[n + 1] : SSet.{w + 2}) ⟶ C}
    {h₀ : SSet.ι₀ ≫ G = fst K ∂Δ[n + 1] ≫ SSet.ι₀ ≫ h}
    {h₁ : SSet.ι₁ ≫ G = snd K ∂Δ[n + 1] ≫ v}
    (hσ : (altSlice.lift G v h₀ h₁).app _ (boundaryVertex n 0) = altSlice.coconeVertex h x hx) :
    (atVertex (boundaryVertex n 0) ▷ Δ[1]) ≫ G = h ∧ v.app _ (boundaryVertex n 0) = x := by
  refine ⟨?_, ?_⟩
  · rw [atVertex_eq, comp_whiskerRight, Category.assoc]
    have hG' : ((K ◁ (SSet.yonedaEquiv (n := ⦋0⦌)).symm (boundaryVertex n 0)) ▷ Δ[1]) ≫ G =
        (fst K Δ[0] ▷ Δ[1]) ≫ h :=
      congrArg (fun s : (altSlice (SSet.ι₀ ≫ h)) _⦋0⦌ => s.1.1) hσ
    rw [hG', ← comp_whiskerRight_assoc, lift_fst, MonoidalCategory.id_whiskerRight,
      Category.id_comp]
  · have hv' : (SSet.yonedaEquiv (n := ⦋0⦌)).symm (boundaryVertex n 0) ≫ v = SSet.const x :=
      congrArg (fun s : (altSlice (SSet.ι₀ ≫ h)) _⦋0⦌ => s.1.2) hσ
    have hv'' := congrArg (fun q : (Δ[0] : SSet.{w + 2}) ⟶ C => SSet.yonedaEquiv q) hv'
    exact ((SSet.yonedaEquiv_comp _ _).trans
      (congrArg (fun z => v.app _ z) (Equiv.apply_symm_apply _ _))).symm.trans
        (hv''.trans (SSet.yonedaEquiv_const x))

theorem comap_endAt_ofHom {C : SSet.{w + 2}} {inc : C ⟶ PrOp.{w} k} {G : X ⊗ Δ[1] ⟶ C}
    {ε : Fin 2} {g : X ⟶ L} {q : L ⟶ C} (h : endAt X ε ≫ G = g ≫ q) :
    (CellMap.ofHom (G ≫ inc)).comap (endAt X ε) = (CellMap.ofHom (q ≫ inc)).comap g := by
  rw [← ofHom_comp, ← ofHom_comp, ← Category.assoc, h, Category.assoc]

/-- If the cocone of a map is universal, the map is a colimit cocone. -/
theorem isColimitCocone_of_isUniversal
    (h : K ⊗ Δ[1] ⟶ (underlying (PrOp.proj.{w} k) : SSet.{w + 2}))
    {x : (underlying (PrOp.proj.{w} k) : SSet.{w + 2}) _⦋0⦌} (hx : SSet.ι₁ ≫ h = SSet.const x)
    {E : PrOp.Fam.{w} k}
    (h₁ : (ofHom (h ≫ (underlying (PrOp.proj k)).ι)).comap (endAt K 1) = constData K E)
    (hE : (ofHom (underlying (PrOp.proj k)).ι).obj x = E)
    (hU : ((ofHom (h ≫ (underlying (PrOp.proj k)).ι)).cocone (isUnary_ofHom_ι h) h₁).IsUniversal) :
    IsColimitCocone h x := by
  refine ⟨hx, fun n σ hσ => ?_⟩
  obtain ⟨G, v, h₀, h₁', rfl⟩ := altSlice.exists_lift_eq σ
  obtain ⟨hG, hv⟩ := restrict_lift hx hσ
  have hvE : (ofHom (v ≫ (underlying (PrOp.proj k)).ι)).obj (boundaryVertex n 0) = E := by
    rw [ofHom_comp]
    exact (congrArg (ofHom _).obj hv).trans hE
  have e : (ofHom (h ≫ (underlying (PrOp.proj k)).ι)).comap (endAt K 0) =
      ofHom ((SSet.ι₀ ≫ h) ≫ (underlying (PrOp.proj k)).ι) := by
    rw [← ofHom_comp, ← Category.assoc]
    rfl
  obtain ⟨G', V', hG'u, hV'u, hV', hG', e₀, e₁⟩ := exists_extend_cylinder (isUnary_ofHom_ι h) h₁
    hU (isUnary_ofHom_ι G) (isUnary_ofHom_ι v)
    ((comap_endAt_ofHom h₀).trans (congrArg
      (fun D : CellMap k K => D.comap (fst K (∂Δ[n + 1] : SSet.{w + 2}))) e.symm))
    (comap_endAt_ofHom h₁')
    ((ofHom_comp _ _).symm.trans (congrArg ofHom (by rw [← Category.assoc, hG]))) hvE
  refine ⟨altSlice.lift hG'u.hom hV'u.hom ?_ ?_, ?_⟩
  · have e₀' : toHom (G'.comap (endAt _ 0)) = _ := congrArg toHom e₀
    rw [toHom_comap, toHom_comap, e, toHom_ofHom] at e₀'
    rw [← cancel_mono (underlying (PrOp.proj k)).ι, Category.assoc, hG'u.hom_ι]
    exact e₀'.trans (Category.assoc _ _ _).symm
  · have e₁' : toHom (G'.comap (endAt _ 1)) = _ := congrArg toHom e₁
    rw [toHom_comap, toHom_comap] at e₁'
    rw [← cancel_mono (underlying (PrOp.proj k)).ι, Category.assoc, hG'u.hom_ι, Category.assoc,
      hV'u.hom_ι]
    exact e₁'
  · rw [altSlice.comp_lift]
    congr 1
    · rw [← cancel_mono (underlying (PrOp.proj k)).ι, Category.assoc, hG'u.hom_ι, ← toHom_comap,
        hG', toHom_ofHom]
    · rw [← cancel_mono (underlying (PrOp.proj k)).ι, Category.assoc, hV'u.hom_ι, ← toHom_comap,
        hV', toHom_ofHom]

end FactorizationHomology.Bridge

end
